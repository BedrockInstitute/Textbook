```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The earliest disagreement, as an order on codes
<!--zh-->
# 最早分歧，作为码上的序
<!--ja-->
# 最初の相違を符号上の順序として扱う
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter represents the earliest-disagreement order of each finite stage by a set of the constructible universe (`relAt`{.Agda}), gathers these sets into a family indexed by numerals and expresses lookup in the family by a formula (`BeforeAt`{.Agda}). Instantiating the description of the limit-stage order with this formula yields `codeOrder`{.Agda}, the comparison of codes used later in name comparison. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章用可构造宇宙中的集合表示每个有限层上的最早分歧序 (`relAt`{.Agda})，把这些集合组成以数码为索引的族，并用公式表达对该族的查找 (`BeforeAt`{.Agda})。以这条公式实例化极限层之序的描述，得到 `codeOrder`{.Agda}，即后文名字比较所用的码的比较关系。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、各有限段階上の最初の相違による順序を構成可能宇宙の集合で表し (`relAt`{.Agda})、それらを数項で添字づけられた族にまとめ、その族での参照を論理式で表す (`BeforeAt`{.Agda})。この論理式で極限段階の順序の記述を具体化すると `codeOrder`{.Agda} が得られ、これは後の名前の比較で使われるコードの比較関係である。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.EarliestDisagreement {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; sepSheaf; module Connectives; recΩ
        ; absurd♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; var; con; _∈̇_; _≐_; _∧̇_; ¬̇_; ∃̇_; ∀̇∈; ∃̇∈ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; trunc; sep )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber; member )
open import V.Constructions {ℓ} Ωr using ( ∅-empty; #_; ω; ω→ )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #mono; #-inj′ )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; isSheafL; Lset; Lset→isL; IsOrd; Lset-mono )
open import L.Ordinal {ℓ} Ωr using
  ( numeral-ord; #∈ω; ∈#-elim; #∈#-elim; mem-ord; boundingOrd )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ωr
  using ( extensionalL; LsetS; ∅ʟ; finSet; finSet-in; finSet-out; module FinOf )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL; hasReplacementL )
open import L.Recursion {ℓ} Ωr using ( smallDom; mereFunct )
open import L.Axioms.Infinity {ℓ} Ωr using ( ωʟ )
open import L.Choice.FiniteStageOrders {ℓ} Ωr
  using ( before; nullBefore; precedes; Agrees; Witness; finiteStage )
open import L.Choice.LimitStageOrder {ℓ} Ωr
  using ( PrecedesAt; module Precedes; module Described )
open import L.Coding.HierarchySequence {ℓ} Ωr using ( LsetGraphAt; module RecShape )
open import L.Hierarchy {ℓ} Ωr using ( Lset-only; Lset-defines )
open import L.Coding.Model {ℓ} Ωr using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; appAt; appAt-adequate; appC; appC-adequate; domAt-intro )
open import L.Coding.Expressions {ℓ} Ωr using ( numL; extAt; extAt-out; extAt-in; extAt-in-both )
import FOL.Absoluteness
import FOL.ZFModel
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_; isSetS )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

```agda
open import Cubical.Data.Nat.Order using
  ( _<_; <-trans; <-asym; pred-≤-pred; <-wellfounded; _≟_ )
import Cubical.Data.Nat.Order as NatOrder
open import Cubical.Induction.WellFounded using ( module WFI )
open import Cubical.Data.FinData.Properties using ( toℕ<n; enum; toℕ∘enum )
```

```agda
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )

private
  recP : ∀ {ℓx} {X : Type ℓx} (u v : V♯) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
  recP u v f t = rec♯ ((u ≡ v) , trunc u v) (λ P d g → sep P d u v g) f t

  recS : ∀ {ℓx} {X : Type ℓx} (u v : S) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
  recS u v f t = rec♯ ((u ≡ v) , isSetS u v) (λ P d g → sepSheaf isSheafL P d u v g) f t

  sh2 : ∀ {n} → Fin n → Fin (suc (suc n))
  sh2 i = suc (suc i)

  sh4 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc n))))
  sh4 i = sh2 (sh2 i)

  sh6 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc (suc (suc n))))))
  sh6 i = sh2 (sh4 i)

opaque
  stageS : ℕ → S
  stageS n = LsetS (# n) (numeral-ord n)

  stageS-fst : (n : ℕ) → (stageS n) .fst ≡ finiteStage n
  stageS-fst n = refl

  numS : ℕ → S
  numS k = # k , numL k

  numS-fst : (k : ℕ) → (numS k) .fst ≡ # k
  numS-fst k = refl

  memS : (A : S) (z : V♯) → z ∈ᵗ A .fst → S
  memS A z h = z , isL-trans h (A .snd)

  memS-fst : (A : S) (z : V♯) (h : z ∈ᵗ A .fst) → (memS A z h) .fst ≡ z
  memS-fst A z h = refl

  prS : S → S → S
  prS a b = prʟ a b

  prS-fst : (a b : S) → (prS a b) .fst ≡ pr (a .fst) (b .fst)
  prS-fst a b = prʟ-fst a b

stageEl : (n : ℕ) (x : V♯) → x ∈ᵗ finiteStage n → S
stageEl n x h = x , Lset→isL (# n) (numeral-ord n) x h
```

```agda
pairsAt : (n : ℕ)
        → Σ[ D ∶ S ] ((u v : V♯) → u ∈ᵗ finiteStage n → v ∈ᵗ finiteStage n
                     → pr u v ∈ᵗ D .fst)
pairsAt n = d .fst , onPair
  where
  ixL : ⟪ finiteStage n ⟫ → S
  ixL m = ⟪ finiteStage n ⟫↪ m
        , Lset→isL (# n) (numeral-ord n) (⟪ finiteStage n ⟫↪ m)
            (member (finiteStage n) m)

  d : Σ[ D ∶ S ] ((p : ⟪ finiteStage n ⟫ × ⟪ finiteStage n ⟫)
                  → ⟨ prʟ (ixL (p .fst)) (ixL (p .snd)) ∈ˢ D ⟩♯)
  d = smallDom (⟪ finiteStage n ⟫ × ⟪ finiteStage n ⟫)
        (λ p → prʟ (ixL (p .fst)) (ixL (p .snd)))

  onPair : (u v : V♯) → u ∈ᵗ finiteStage n → v ∈ᵗ finiteStage n
         → pr u v ∈ᵗ (d .fst) .fst
  onPair u v hu hv = subst (λ t → t ∈ᵗ (d .fst) .fst)
    (prʟ-fst (ixL (fu .fst)) (ixL (fv .fst)) ∙ cong₂ pr (fu .snd) (fv .snd))
    (d .snd (fu .fst , fv .fst))
    where
    fu = ∈-asFiber {z = u} {v = finiteStage n} hu
    fv = ∈-asFiber {z = v} {v = finiteStage n} hv

precedes-map : (R R' : V♯ → V♯ → hProp (ℓ-suc ℓ)) (A x y : V♯)
             → ((w z : V♯) → w ∈ᵗ A → z ∈ᵗ A → ⟨ R' w z ⟩ → ⟨ R w z ⟩)
             → ⟨ precedes R A x y ⟩ → ⟨ precedes R' A x y ⟩
precedes-map R R' A x y f = map♯ step
  where
  step : Σ[ z ∶ V♯ ] Witness R A x y z → Σ[ z ∶ V♯ ] Witness R' A x y z
  step (z , (z∈A , (z∈y , (z∉x , ag)))) =
    z , (z∈A , (z∈y , (z∉x , ag')))
    where
    ag' : Agrees R' A x y z
    ag' w w∈A hR' = ag w w∈A (f w z w∈A z∈A hR')

RelCond : (R A A' : S) → Formula S 1
RelCond R A A' =
  ∃̇ ( (var zero ≐ con R)
    ∧̇ ∃̇ ( (var zero ≐ con A)
         ∧̇ ∃̇∈ (con A') ( ∃̇∈ (con A')
              ( prAtL (sh2 (sh2 zero)) (suc zero) zero
              ∧̇ PrecedesAt (sh2 (suc zero)) (sh2 zero) (suc zero) zero ) ) ) )

opaque
  relAt : ℕ → S
  relAt 0    = ∅ʟ
  relAt (suc n) =
    hasSeparationL (pairsAt (suc n) .fst)
      (RelCond (relAt n) (stageS n) (stageS (suc n))) .fst .fst

  relAt-zero : relAt zero ≡ ∅ʟ
  relAt-zero = refl

  relAt-mem : (n : ℕ) (z : S)
            → (z ∈ˢ relAt (suc n))
            ≡ ( (z ∈ˢ pairsAt (suc n) .fst)
              ∧̃ ((z ∷ []) ⊨ RelCond (relAt n) (stageS n) (stageS (suc n))) )
  relAt-mem n =
    hasSeparationL (pairsAt (suc n) .fst)
      (RelCond (relAt n) (stageS n) (stageS (suc n))) .fst .snd

Rel : ℕ → V♯ → V♯ → hProp (ℓ-suc ℓ)
Rel n a b = (pr a b ∈ (relAt n) .fst) .fst

private
  s1 : Fin 5
  s1 = suc zero
  s2 : Fin 5
  s2 = sh2 zero

  s3 : Fin 5
  s3 = sh2 (suc zero)
  s4 : Fin 5
  s4 = sh2 (sh2 zero)

RelOf : (k : ℕ) → V♯ → Type (ℓ-suc ℓ)
RelOf k zv = Σ[ x ∶ S ] Σ[ y ∶ S ]
  ( x .fst ∈ᵗ finiteStage k
  × ( y .fst ∈ᵗ finiteStage k
    × ( (zv ≡ pr (x .fst) (y .fst)) × ⟨ before k (x .fst) (y .fst) ⟩ ) ) )

relAt-out : (k : ℕ) (zv : V♯) → zv ∈ᵗ (relAt k) .fst → ∥ RelOf k zv ∥♯[ ℓ ]
relAt-in  : (k : ℕ) (zv : V♯) → RelOf k zv → zv ∈ᵗ (relAt k) .fst

relAt-out 0 zv h = ⊥₀-rec
  (∅-empty zv (subst (λ t → zv ∈ᵗ t .fst) relAt-zero h))
relAt-out (suc n) zv h = bind♯ cond
  (λ { (r , (qr , ha)) → bind♯ ha
    (λ { (a , (qa , hx)) → bind♯ hx
      (λ { (x , (x∈ , hy)) → map♯ (atY r a x qr qa x∈) hy }) }) })
  where
  zS : S
  zS = memS (relAt (suc n)) zv h

  qz : zS .fst ≡ zv
  qz = memS-fst (relAt (suc n)) zv h

  cond : ⟨ (zS ∷ []) ⊨ RelCond (relAt n) (stageS n) (stageS (suc n)) ⟩♯
  cond = subst ⟨_⟩♯ (relAt-mem n zS)
    (subst (λ t → t ∈ᵗ (relAt (suc n)) .fst) (sym qz) h) .snd

  Body : (r a x y : S) → Type (ℓ-suc ℓ)
  Body r a x y =
      ⟨ (y ∷ x ∷ a ∷ r ∷ zS ∷ []) ⊨ prAtL s4 s1 zero ⟩♯
    × ⟨ (y ∷ x ∷ a ∷ r ∷ zS ∷ []) ⊨ PrecedesAt s3 s2 s1 zero ⟩♯

  AtY : (r a x : S) → Type (ℓ-suc ℓ)
  AtY r a x = Σ[ y ∶ S ] ((y .fst ∈ᵗ (stageS (suc n)) .fst) × Body r a x y)

  atY : (r a x : S) → r .fst ≡ (relAt n) .fst → a .fst ≡ (stageS n) .fst
      → x .fst ∈ᵗ (stageS (suc n)) .fst → AtY r a x → RelOf (suc n) zv
  atY r a x qr qa x∈ (y , (y∈ , (hpr , hprec))) =
    x , (y , ( subst (λ t → x .fst ∈ᵗ t) (stageS-fst (suc n)) x∈
             , ( subst (λ t → y .fst ∈ᵗ t) (stageS-fst (suc n)) y∈
               , (sym qz ∙ qpair , below) ) ) )
    where
    Rrep : (s t : S) → pr (s .fst) (t .fst) ∈ᵗ (lookup s3 (y ∷ x ∷ a ∷ r ∷ zS ∷ [])) .fst
         → ⟨ Rel n (s .fst) (t .fst) ⟩
    Rrep s t p = subst (λ w → pr (s .fst) (t .fst) ∈ᵗ w) qr p

    Rfill : (s t : S) → ⟨ Rel n (s .fst) (t .fst) ⟩
          → pr (s .fst) (t .fst) ∈ᵗ (lookup s3 (y ∷ x ∷ a ∷ r ∷ zS ∷ [])) .fst
    Rfill s t p = subst (λ w → pr (s .fst) (t .fst) ∈ᵗ w) (sym qr) p

    module P = Precedes s3 s2 s1 zero (y ∷ x ∷ a ∷ r ∷ zS ∷ [])
                        (Rel n) Rrep Rfill

    onStage : ⟨ precedes (Rel n) (finiteStage n) (x .fst) (y .fst) ⟩
    onStage = subst (λ w → ⟨ precedes (Rel n) w (x .fst) (y .fst) ⟩)
      (qa ∙ stageS-fst n) (P.PrecedesAt-out hprec)

    below : ⟨ before (suc n) (x .fst) (y .fst) ⟩
    below = precedes-map (Rel n) (before n) (finiteStage n) (x .fst) (y .fst)
      (λ w t hw ht hb → relAt-in n (pr w t)
        (stageEl n w hw , (stageEl n t ht , (hw , (ht , (refl , hb))))))
      onStage

    qpair : zS .fst ≡ pr (x .fst) (y .fst)
    qpair = subst ⟨_⟩♯ (prAtL-adequate s4 s1 zero (y ∷ x ∷ a ∷ r ∷ zS ∷ [])) hpr

relAt-in 0 zv (x , (y , (x∈ , (y∈ , (qq , hb))))) = ⊥*-rec hb
relAt-in (suc n) zv (x , (y , (x∈ , (y∈ , (qq , hb))))) =
  subst (λ t → t ∈ᵗ (relAt (suc n)) .fst) (prS-fst x y ∙ sym qq)
    (subst ⟨_⟩♯ (sym (relAt-mem n (prS x y))) (inBound , cond))
  where
  inBound : ⟨ prS x y ∈ˢ pairsAt (suc n) .fst ⟩♯
  inBound = subst (λ t → t ∈ᵗ (pairsAt (suc n) .fst) .fst) (sym (prS-fst x y))
    (pairsAt (suc n) .snd (x .fst) (y .fst) x∈ y∈)

  module P = Precedes s3 s2 s1 zero
                      (y ∷ x ∷ stageS n ∷ relAt n ∷ prS x y ∷ [])
                      (Rel n) (λ _ _ p → p) (λ _ _ p → p)

  held : ⟨ precedes (Rel n) (finiteStage n) (x .fst) (y .fst) ⟩
  held = precedes-map (before n) (Rel n) (finiteStage n) (x .fst) (y .fst)
    (λ w t hw ht hR → rec♯ (before n w t) (nullBefore n w t) (readBack w t)
      (relAt-out n (pr w t) hR))
    hb
    where
    readBack : (w t : V♯) → RelOf n (pr w t) → ⟨ before n w t ⟩
    readBack w t (p , (q , (p∈ , (q∈ , (qq' , hbf))))) =
      subst2 (λ s u → ⟨ before n s u ⟩)
        (sym (pr-inj qq' .fst)) (sym (pr-inj qq' .snd)) hbf

  hprec : ⟨ (y ∷ x ∷ stageS n ∷ relAt n ∷ prS x y ∷ [])
          ⊨ PrecedesAt s3 s2 s1 zero ⟩♯
  hprec = P.PrecedesAt-in
    (subst (λ w → ⟨ precedes (Rel n) w (x .fst) (y .fst) ⟩) (sym (stageS-fst n))
      held)

  hpr : ⟨ (y ∷ x ∷ stageS n ∷ relAt n ∷ prS x y ∷ []) ⊨ prAtL s4 s1 zero ⟩♯
  hpr = subst ⟨_⟩♯
    (sym (prAtL-adequate s4 s1 zero
      (y ∷ x ∷ stageS n ∷ relAt n ∷ prS x y ∷ []))) (prS-fst x y)

  onStage : (w : V♯) → w ∈ᵗ finiteStage (suc n)
          → w ∈ᵗ (stageS (suc n)) .fst
  onStage w hw = subst (λ t → w ∈ᵗ t) (sym (stageS-fst (suc n))) hw

  cond : ⟨ (prS x y ∷ []) ⊨ RelCond (relAt n) (stageS n) (stageS (suc n)) ⟩♯
  cond = ∣ relAt n , (refl
       , ∣ stageS n , (refl
       , ∣ x , (onStage (x .fst) x∈
       , ∣ y , (onStage (y .fst) y∈ , (hpr , hprec)) ∣♯) ∣♯) ∣♯) ∣♯

relAt-rep : (n : ℕ) (u v : V♯)
          → u ∈ᵗ finiteStage n → v ∈ᵗ finiteStage n
          → pr u v ∈ᵗ (relAt n) .fst → ⟨ before n u v ⟩
relAt-rep n u v hu hv h =
  rec♯ (before n u v) (nullBefore n u v) read (relAt-out n (pr u v) h)
  where
  read : RelOf n (pr u v) → ⟨ before n u v ⟩
  read (p , (q , (p∈ , (q∈ , (qq , hbf))))) =
    subst2 (λ s t → ⟨ before n s t ⟩)
      (sym (pr-inj qq .fst)) (sym (pr-inj qq .snd)) hbf

relAt-fill : (n : ℕ) (u v : V♯)
           → u ∈ᵗ finiteStage n → v ∈ᵗ finiteStage n
           → ⟨ before n u v ⟩ → pr u v ∈ᵗ (relAt n) .fst
relAt-fill n u v hu hv h = relAt-in n (pr u v)
  (stageEl n u hu , (stageEl n v hv , (hu , (hv , (refl , h)))))
```

```agda
Held : S → V♯ → V♯ → hProp (ℓ-suc ℓ)
Held r a b = (pr a b ∈ r .fst) .fst

opaque
  RelBodyAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  RelBodyAt z b f =
    ∃̇ ( (var zero ∈̇ var (suc b))
      ∧̇ ( ∀̇∈ (var (suc b)) (¬̇ (var (suc zero) ∈̇ var zero))
        ∧̇ ∃̇ ( appAt (sh2 f) (suc zero) zero
             ∧̇ ∃̇ ( LsetGraphAt zero (suc (suc zero))
                  ∧̇ ∃̇ ( LsetGraphAt zero (sh4 b)
                       ∧̇ ∃̇∈ (var zero)
                            ( ∃̇∈ (var (suc zero))
                                ( prAtL (sh6 z) (suc zero) zero
                                ∧̇ PrecedesAt (suc (suc (suc (suc zero))))
                                              (suc (suc (suc zero)))
                                              (suc zero) zero ) ) ) ) ) ) )

StepOf : ∀ {n} → Fin n → Fin n → Vec S n → V♯ → Type (ℓ-suc ℓ)
StepOf b f γ zv =
  Σ[ c ∶ S ] Σ[ r ∶ S ] Σ[ x ∶ S ] Σ[ y ∶ S ]
    ( c .fst ∈ᵗ (lookup b γ) .fst
    × ( ((d : S) → d .fst ∈ᵗ (lookup b γ) .fst → c .fst ∈ᵗ d .fst → ⊥₀)
      × ( pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
        × ( x .fst ∈ᵗ Lset ((lookup b γ) .fst)
          × ( y .fst ∈ᵗ Lset ((lookup b γ) .fst)
            × ( (zv ≡ pr (x .fst) (y .fst))
              × ⟨ precedes (Held r) (Lset (c .fst)) (x .fst) (y .fst) ⟩ ) ) ) ) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (z b f : Fin n) (γ : Vec S n)
         (ob : IsOrd ((lookup b γ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Body : (c r A A' x y : S) → Type (ℓ-suc ℓ)
    Body c r A A' x y =
        ⟨ (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ) ⊨ prAtL (sh6 z) (suc zero) zero ⟩♯
      × ⟨ (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ)
          ⊨ PrecedesAt (suc (suc (suc (suc zero)))) (suc (suc (suc zero)))
                       (suc zero) zero ⟩♯

    AtY : (c r A A' x : S) → Type (ℓ-suc ℓ)
    AtY c r A A' x = Σ[ y ∶ S ] ((y .fst ∈ᵗ A' .fst) × Body c r A A' x y)

    MaxOf : (c : S) → Type (ℓ-suc ℓ)
    MaxOf c = (d : S) → d .fst ∈ᵗ (lookup b γ) .fst → c .fst ∈ᵗ d .fst
            → ⊥₀

    atY : (c r A A' x : S) → c .fst ∈ᵗ (lookup b γ) .fst → MaxOf c
        → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
        → A .fst ≡ Lset (c .fst) → A' .fst ≡ Lset ((lookup b γ) .fst)
        → x .fst ∈ᵗ A' .fst
        → AtY c r A A' x → StepOf b f γ ((lookup z γ) .fst)
    atY c r A A' x c∈ cmax hf qA qA' x∈ (y , (y∈ , (hpr , hprec))) =
      c , (r , (x , (y , (c∈ , (cmax , (hf
        , ( subst (λ t → x .fst ∈ᵗ t) qA' x∈
          , ( subst (λ t → y .fst ∈ᵗ t) qA' y∈
            , (qpair , hprec') ) ) ) ) ) ) ) )
      where
      module P = Precedes (suc (suc (suc (suc zero)))) (suc (suc (suc zero)))
                          (suc zero) zero (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ)
                          (Held r) (λ _ _ p → p) (λ _ _ p → p)

      hprec' : ⟨ precedes (Held r) (Lset (c .fst)) (x .fst) (y .fst) ⟩
      hprec' = subst (λ t → ⟨ precedes (Held r) t (x .fst) (y .fst) ⟩) qA
        (P.PrecedesAt-out hprec)

      qpair : (lookup z γ) .fst ≡ pr (x .fst) (y .fst)
      qpair = subst ⟨_⟩♯
        (prAtL-adequate (sh6 z) (suc zero) zero
          (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ)) hpr

    AtX : (c r A A' : S) → Type (ℓ-suc ℓ)
    AtX c r A A' = Σ[ x ∶ S ] ((x .fst ∈ᵗ A' .fst) × ∥ AtY c r A A' x ∥♯[ ℓ ])

    atX : (c r A A' : S) → c .fst ∈ᵗ (lookup b γ) .fst → MaxOf c
        → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
        → A .fst ≡ Lset (c .fst) → A' .fst ≡ Lset ((lookup b γ) .fst)
        → AtX c r A A' → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
    atX c r A A' c∈ cmax hf qA qA' (x , (x∈ , hy)) =
      map♯ (atY c r A A' x c∈ cmax hf qA qA' x∈) hy

    AtA' : (c r A : S) → Type (ℓ-suc ℓ)
    AtA' c r A = Σ[ A' ∶ S ]
      ( ⟨ (A' ∷ A ∷ r ∷ c ∷ γ) ⊨ LsetGraphAt zero (sh4 b) ⟩♯
      × ∥ AtX c r A A' ∥♯[ ℓ ] )

    atA' : (c r A : S) → c .fst ∈ᵗ (lookup b γ) .fst → MaxOf c
         → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
         → A .fst ≡ Lset (c .fst)
         → AtA' c r A → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
    atA' c r A c∈ cmax hf qA (A' , (hg , hx)) =
      bind♯ hx (atX c r A A' c∈ cmax hf qA qA')
      where
      qA' : A' .fst ≡ Lset ((lookup b γ) .fst)
      qA' = Lset-only zero (sh4 b) (A' ∷ A ∷ r ∷ c ∷ γ) hg ob

    AtA : (c r : S) → Type (ℓ-suc ℓ)
    AtA c r = Σ[ A ∶ S ]
      ( ⟨ (A ∷ r ∷ c ∷ γ) ⊨ LsetGraphAt zero (suc (suc zero)) ⟩♯
      × ∥ AtA' c r A ∥♯[ ℓ ] )

    atA : (c r : S) → c .fst ∈ᵗ (lookup b γ) .fst → MaxOf c
        → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
        → AtA c r → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
    atA c r c∈ cmax hf (A , (hg , hA')) =
      bind♯ hA' (atA' c r A c∈ cmax hf qA)
      where
      qA : A .fst ≡ Lset (c .fst)
      qA = Lset-only zero (suc (suc zero)) (A ∷ r ∷ c ∷ γ) hg
        (mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈)

    AtR : (c : S) → Type (ℓ-suc ℓ)
    AtR c = Σ[ r ∶ S ]
      ( ⟨ (r ∷ c ∷ γ) ⊨ appAt (sh2 f) (suc zero) zero ⟩♯ × ∥ AtA c r ∥♯[ ℓ ] )

    atR : (c : S) → c .fst ∈ᵗ (lookup b γ) .fst → MaxOf c
        → AtR c → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
    atR c c∈ cmax (r , (happ , hA)) = bind♯ hA (atA c r c∈ cmax hf)
      where
      hf : pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
      hf = subst ⟨_⟩♯ (appAt-adequate (sh2 f) (suc zero) zero (r ∷ c ∷ γ)) happ

    AtC : Type (ℓ-suc ℓ)
    AtC = Σ[ c ∶ S ]
      ( c .fst ∈ᵗ (lookup b γ) .fst
      × ( ⟨ (c ∷ γ) ⊨ ∀̇∈ (var (suc b)) (¬̇ (var (suc zero) ∈̇ var zero)) ⟩♯
        × ∥ AtR c ∥♯[ ℓ ] ) )

    atC : AtC → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
    atC (c , (c∈ , (hmax , hr))) = bind♯ hr (atR c c∈ cmax)
      where
      cmax : MaxOf c
      cmax d hd hc = lower (hmax d hd hc)

  opaque
    unfolding RelBodyAt

    RelBody-out : ⟨ γ ⊨ RelBodyAt z b f ⟩♯
                → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
    RelBody-out h = bind♯ h atC

    RelBody-in : StepOf b f γ ((lookup z γ) .fst) → ⟨ γ ⊨ RelBodyAt z b f ⟩♯
    RelBody-in (c , (r , (x , (y , (c∈ , (cmax , (hf , (x∈ , (y∈
               , (qpair , hprec))))))))))
      = ∣ c , (c∈ , (hmax , ∣ r , (happ , ∣ A , (hgA , ∣ A' , (hgA'
        , ∣ x , (x∈ , ∣ y , (y∈ , (hpr , hprec')) ∣♯) ∣♯) ∣♯) ∣♯) ∣♯)) ∣♯
      where
      oc : IsOrd (c .fst)
      oc = mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈

      A : S
      A = LsetS (c .fst) oc

      A' : S
      A' = LsetS ((lookup b γ) .fst) ob

      hmax : ⟨ (c ∷ γ) ⊨ ∀̇∈ (var (suc b)) (¬̇ (var (suc zero) ∈̇ var zero)) ⟩♯
      hmax d hd hc = lift (cmax d hd hc)

      happ : ⟨ (r ∷ c ∷ γ) ⊨ appAt (sh2 f) (suc zero) zero ⟩♯
      happ = subst ⟨_⟩♯
        (sym (appAt-adequate (sh2 f) (suc zero) zero (r ∷ c ∷ γ))) hf

      hgA : ⟨ (A ∷ r ∷ c ∷ γ) ⊨ LsetGraphAt zero (suc (suc zero)) ⟩♯
      hgA = Lset-defines zero (suc (suc zero)) (A ∷ r ∷ c ∷ γ) oc refl

      hgA' : ⟨ (A' ∷ A ∷ r ∷ c ∷ γ) ⊨ LsetGraphAt zero (sh4 b) ⟩♯
      hgA' = Lset-defines zero (sh4 b) (A' ∷ A ∷ r ∷ c ∷ γ) ob refl

      hpr : ⟨ (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ) ⊨ prAtL (sh6 z) (suc zero) zero ⟩♯
      hpr = subst ⟨_⟩♯
        (sym (prAtL-adequate (sh6 z) (suc zero) zero
          (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ))) qpair

      module P = Precedes (suc (suc (suc (suc zero)))) (suc (suc (suc zero)))
                          (suc zero) zero (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ)
                          (Held r) (λ _ _ p → p) (λ _ _ p → p)

      hprec' : ⟨ (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ)
               ⊨ PrecedesAt (suc (suc (suc (suc zero)))) (suc (suc (suc zero)))
                            (suc zero) zero ⟩♯
      hprec' = P.PrecedesAt-in hprec
```

</div>
</details>

```agda
opaque
  RelStepAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  RelStepAt v b f = extAt v (RelBodyAt zero (suc b) (suc f))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (v b f : Fin n) (γ : Vec S n)
         (ob : IsOrd ((lookup b γ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  opaque
    unfolding RelStepAt

    RelStep-out : ⟨ γ ⊨ RelStepAt v b f ⟩♯ → (w : S)
                → w .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ (w .fst) ∥♯[ ℓ ]
    RelStep-out h w hw = RelBody-out zero (suc b) (suc f) (w ∷ γ) ob
      (extAt-out v (RelBodyAt zero (suc b) (suc f)) γ h w hw)

    RelStep-back : ⟨ γ ⊨ RelStepAt v b f ⟩♯ → (w : S) → StepOf b f γ (w .fst)
                 → w .fst ∈ᵗ (lookup v γ) .fst
    RelStep-back h w s = extAt-in v (RelBodyAt zero (suc b) (suc f)) γ h w
      (RelBody-in zero (suc b) (suc f) (w ∷ γ) ob s)

    RelStep-in : ((w : S) → w .fst ∈ᵗ (lookup v γ) .fst
                  → ∥ StepOf b f γ (w .fst) ∥♯[ ℓ ])
               → ((w : S) → StepOf b f γ (w .fst)
                  → w .fst ∈ᵗ (lookup v γ) .fst)
               → ⟨ γ ⊨ RelStepAt v b f ⟩♯
    RelStep-in into back = extAt-in-both v (RelBodyAt zero (suc b) (suc f)) γ
      (λ w hw → recΩ ((w ∷ γ) ⊨ RelBodyAt zero (suc b) (suc f))
        (RelBody-in zero (suc b) (suc f) (w ∷ γ) ob) (into w hw))
      (λ w h → recΩ (w .fst ∈ (lookup v γ) .fst) (back w)
        (RelBody-out zero (suc b) (suc f) (w ∷ γ) ob h))
```

</div>
</details>

```agda
module A = RecShape RelStepAt
open A using ( ApproxAt; ApproxAt-value; ApproxAt-step
             ; ApproxAt-in; GraphOf; PairOf )
     renaming ( GraphAt to RelGraphAt; Graph-in to RelGraph-in
              ; Graph-out to RelGraph-out; PairGraphAt to PairRelGraphAt
              ; PairGraph-in to PairRelGraph-in
              ; PairGraph-out to PairRelGraph-out )
```

```agda
Values : S → ℕ → Type (ℓ-suc ℓ)
Values g k = (m : ℕ) → m < k → (w : S)
           → pr (# m) (w .fst) ∈ᵗ g .fst → w .fst ≡ (relAt m) .fst

Entries : S → ℕ → Type (ℓ-suc ℓ)
Entries g k = (m : ℕ) → m < k → pr (# m) ((relAt m) .fst) ∈ᵗ g .fst

before-suc : (k : ℕ) (x y : V♯) → ⟨ before k x y ⟩ → Σ[ m ∶ ℕ ] (k ≡ suc m)
before-suc 0    x y h = ⊥*-rec h
before-suc (suc m) x y h = m , refl
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (v b f : Fin n) (γ : Vec S n) (k : ℕ)
         (qb : (lookup b γ) .fst ≡ # k)
         (vals : Values (lookup f γ) k) (ents : Entries (lookup f γ) k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    ob : IsOrd ((lookup b γ) .fst)
    ob = subst IsOrd (sym qb) (numeral-ord k)

    into : (x : V♯) → StepOf b f γ x → x ∈ᵗ (relAt k) .fst
    into x (c , (r , (xx , (yy , (c∈ , (cmax , (hf , (xx∈ , (yy∈
           , (qx , hprec)))))))))) =
      recΩ (x ∈ (relAt k) .fst) atC
        (∈#-elim k (c .fst) (subst (λ t → c .fst ∈ᵗ t) qb c∈))
      where
      atC : Σ[ m ∶ ℕ ] ((m < k) × (c .fst ≡ # m)) → x ∈ᵗ (relAt k) .fst
      atC (m , (hm , qc)) = relAt-in k x
        (xx , (yy , (xxk , (yyk , (qx , below)))))
        where
        ksuc : k ≡ suc m
        ksuc = decide (suc m ≟ k)
          where
          decide : NatOrder.Trichotomy (suc m) k → k ≡ suc m
          decide (NatOrder.lt hlt) = ⊥₀-rec
            (cmax (numS (suc m))
              (subst (λ t → (numS (suc m)) .fst ∈ᵗ t) (sym qb)
                (subst (λ t → t ∈ᵗ # k) (sym (numS-fst (suc m)))
                  (#mono (suc m) k hlt)))
              (subst (λ t → c .fst ∈ᵗ t) (sym (numS-fst (suc m)))
                (subst (λ t → t ∈ᵗ # (suc m)) (sym qc)
                  (#mono m (suc m) NatOrder.≤-refl))))
          decide (NatOrder.eq e) = sym e
          decide (NatOrder.gt hgt) = ⊥₀-rec (<-asym hm (pred-≤-pred hgt))

        xxk : xx .fst ∈ᵗ finiteStage k
        xxk = subst (λ t → xx .fst ∈ᵗ Lset t) qb xx∈

        yyk : yy .fst ∈ᵗ finiteStage k
        yyk = subst (λ t → yy .fst ∈ᵗ Lset t) qb yy∈

        rval : r .fst ≡ (relAt m) .fst
        rval = vals m hm r
          (subst (λ t → pr t (r .fst) ∈ᵗ (lookup f γ) .fst) qc hf)

        atM : ⟨ precedes (Rel m) (finiteStage m) (xx .fst) (yy .fst) ⟩
        atM = subst (λ t → ⟨ precedes (λ s u → (pr s u ∈ t) .fst) (finiteStage m)
                              (xx .fst) (yy .fst) ⟩) rval
          (subst (λ t → ⟨ precedes (Held r) (Lset t) (xx .fst) (yy .fst) ⟩) qc
            hprec)

        below : ⟨ before k (xx .fst) (yy .fst) ⟩
        below = subst (λ j → ⟨ before j (xx .fst) (yy .fst) ⟩) (sym ksuc)
          (precedes-map (Rel m) (before m) (finiteStage m) (xx .fst) (yy .fst)
            (λ w t hw ht hbf → relAt-fill m w t hw ht hbf) atM)

    from : (x : V♯) → RelOf k x → StepOf b f γ x
    from x (xx , (yy , (xx∈ , (yy∈ , (qx , hbf))))) =
      numS m , (relAt m , (xx , (yy , (c∈ , (cmax , (hf , (xxb , (yyb
        , (qx , hprec)))))))))
      where
      m : ℕ
      m = before-suc k (xx .fst) (yy .fst) hbf .fst

      qk : k ≡ suc m
      qk = before-suc k (xx .fst) (yy .fst) hbf .snd

      hm : m < k
      hm = subst (λ j → m < j) (sym qk) NatOrder.≤-refl

      c∈ : (numS m) .fst ∈ᵗ (lookup b γ) .fst
      c∈ = subst (λ t → (numS m) .fst ∈ᵗ t) (sym qb)
        (subst (λ t → t ∈ᵗ # k) (sym (numS-fst m)) (#mono m k hm))

      cmax : (d : S) → d .fst ∈ᵗ (lookup b γ) .fst
           → (numS m) .fst ∈ᵗ d .fst → ⊥₀
      cmax d hd hc = absurd♯ step
        (∈#-elim k (d .fst) (subst (λ t → d .fst ∈ᵗ t) qb hd))
        where
        step : Σ[ j ∶ ℕ ] ((j < k) × (d .fst ≡ # j)) → ⊥₀
        step (j , (hj , qd)) = <-asym mj (pred-≤-pred (subst (λ i → j < i) qk hj))
          where
          mj : m < j
          mj = #∈#-elim m j
            (subst (λ t → t ∈ᵗ # j) (numS-fst m)
              (subst (λ t → (numS m) .fst ∈ᵗ t) qd hc))

      hf : pr ((numS m) .fst) ((relAt m) .fst) ∈ᵗ (lookup f γ) .fst
      hf = subst (λ t → pr t ((relAt m) .fst) ∈ᵗ (lookup f γ) .fst)
        (sym (numS-fst m)) (ents m hm)

      xxb : xx .fst ∈ᵗ Lset ((lookup b γ) .fst)
      xxb = subst (λ t → xx .fst ∈ᵗ Lset t) (sym qb) xx∈

      yyb : yy .fst ∈ᵗ Lset ((lookup b γ) .fst)
      yyb = subst (λ t → yy .fst ∈ᵗ Lset t) (sym qb) yy∈

      hprec : ⟨ precedes (Held (relAt m)) (Lset ((numS m) .fst))
                 (xx .fst) (yy .fst) ⟩
      hprec = subst (λ t → ⟨ precedes (Held (relAt m)) (Lset t)
                              (xx .fst) (yy .fst) ⟩) (sym (numS-fst m))
        (precedes-map (before m) (Rel m) (finiteStage m) (xx .fst) (yy .fst)
          (λ w t hw ht hR → relAt-rep m w t hw ht hR)
          (subst (λ j → ⟨ before j (xx .fst) (yy .fst) ⟩) qk hbf))

  step-rel : ⟨ γ ⊨ RelStepAt v b f ⟩♯ → (lookup v γ) .fst ≡ (relAt k) .fst
  step-rel h = cong (λ p → p .fst) (extensionalL {a = lookup v γ} {b = relAt k} pt)
    where
    fwd : (x : S) → x .fst ∈ᵗ (lookup v γ) .fst → x .fst ∈ᵗ (relAt k) .fst
    fwd x hx = recΩ (x .fst ∈ (relAt k) .fst) (into (x .fst))
      (RelStep-out v b f γ ob h x hx)

    bwd : (x : S) → x .fst ∈ᵗ (relAt k) .fst → x .fst ∈ᵗ (lookup v γ) .fst
    bwd x hx = recΩ (x .fst ∈ (lookup v γ) .fst)
      (λ ro → RelStep-back v b f γ ob h x (from (x .fst) ro))
      (relAt-out k (x .fst) hx)

    pt : (x : S) → (x ∈ˢ lookup v γ) ≡ (x ∈ˢ relAt k)
    pt x = hProp♯≡ (fwd x) (bwd x)

  rel-step : (lookup v γ) .fst ≡ (relAt k) .fst → ⟨ γ ⊨ RelStepAt v b f ⟩♯
  rel-step q = RelStep-in v b f γ ob toStep backStep
    where
    toStep : (w : S) → w .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ (w .fst) ∥♯[ ℓ ]
    toStep w hw = map♯ (from (w .fst))
      (relAt-out k (w .fst) (subst (λ t → w .fst ∈ᵗ t) q hw))

    backStep : (w : S) → StepOf b f γ (w .fst) → w .fst ∈ᵗ (lookup v γ) .fst
    backStep w st = subst (λ t → w .fst ∈ᵗ t) (sym q) (into (w .fst) st)
```

</div>
</details>

```agda
entryOf : ∀ {n} (f a : Fin n) (γ : Vec S n) (k : ℕ)
        → (lookup a γ) .fst ≡ # k → ⟨ γ ⊨ ApproxAt f a ⟩♯
        → (j : ℕ) → j < k
        → ((u : S) → pr (# j) (u .fst) ∈ᵗ (lookup f γ) .fst
           → u .fst ≡ (relAt j) .fst)
        → pr (# j) ((relAt j) .fst) ∈ᵗ (lookup f γ) .fst
entryOf f a γ k qa h j hj vs =
  recΩ (pr (# j) ((relAt j) .fst) ∈ (lookup f γ) .fst) named
    (ApproxAt-value f a γ h (numS j)
      (subst (λ t → (numS j) .fst ∈ᵗ t) (sym qa)
        (subst (λ t → t ∈ᵗ # k) (sym (numS-fst j)) (#mono j k hj))))
  where
  named : Σ[ u ∶ S ] (pr ((numS j) .fst) (u .fst) ∈ᵗ (lookup f γ) .fst)
        → pr (# j) ((relAt j) .fst) ∈ᵗ (lookup f γ) .fst
  named (u , p) =
    subst (λ t → pr (# j) t ∈ᵗ (lookup f γ) .fst) (vs u p') p'
    where
    p' : pr (# j) (u .fst) ∈ᵗ (lookup f γ) .fst
    p' = subst (λ t → pr t (u .fst) ∈ᵗ (lookup f γ) .fst) (numS-fst j) p
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (f a : Fin n) (γ : Vec S n) (k : ℕ)
         (qa : (lookup a γ) .fst ≡ # k) (h : ⟨ γ ⊨ ApproxAt f a ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Val : ℕ → Type (ℓ-suc ℓ)
    Val m = (m < k) → (w : S) → pr (# m) (w .fst) ∈ᵗ (lookup f γ) .fst
          → w .fst ≡ (relAt m) .fst

  approx-val : (m : ℕ) → Val m
  approx-val = WFI.induction <-wellfounded go
    where
    go : (m : ℕ) → ((j : ℕ) → j < m → Val j) → Val m
    go m IH hm w hw = step-rel zero (suc zero) (sh2 f) (w ∷ numS m ∷ γ) m
      (numS-fst m) vals ents
      (ApproxAt-step f a γ h (numS m) w
        (subst (λ t → pr t (w .fst) ∈ᵗ (lookup f γ) .fst)
          (sym (numS-fst m)) hw))
      where
      vals : Values (lookup (sh2 f) (w ∷ numS m ∷ γ)) m
      vals j hj u hu = IH j hj (<-trans hj hm) u hu

      ents : Entries (lookup (sh2 f) (w ∷ numS m ∷ γ)) m
      ents j hj = entryOf f a γ k qa h j (<-trans hj hm)
        (λ u p → IH j hj (<-trans hj hm) u p)

  approx-ent : (m : ℕ) → m < k
             → pr (# m) ((relAt m) .fst) ∈ᵗ (lookup f γ) .fst
  approx-ent m hm = entryOf f a γ k qa h m hm (approx-val m hm)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (v b : Fin n) (γ : Vec S n) (k : ℕ)
         (qb : (lookup b γ) .fst ≡ # k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  rel-only : ⟨ γ ⊨ RelGraphAt v b ⟩♯ → (lookup v γ) .fst ≡ (relAt k) .fst
  rel-only h = recP ((lookup v γ) .fst) ((relAt k) .fst) read
    (RelGraph-out v b γ h)
    where
    read : GraphOf v b γ → (lookup v γ) .fst ≡ (relAt k) .fst
    read (g , (ha , hs)) =
      step-rel (suc v) (suc b) zero (g ∷ γ) k qb
        (λ m hm w hw → approx-val zero (suc b) (g ∷ γ) k qb ha m hm w hw)
        (λ m hm → approx-ent zero (suc b) (g ∷ γ) k qb ha m hm)
        hs
```

</div>
</details>

```agda
smallStage : (X : Type ℓ) (g : X → S)
           → Σ[ σ ∶ V♯ ] (IsOrd σ × ((x : X) → (g x) .fst ∈ᵗ Lset σ))
smallStage X g = bd .fst , (bd .snd .fst , mem)
  where
  bd = boundingOrd X (λ x → stage ((g x) .fst) (g x .snd))
         (λ x → stage-ord ((g x) .fst) (g x .snd))
  mem : (x : X) → (g x) .fst ∈ᵗ Lset (bd .fst)
  mem x = Lset-mono {α = bd .fst} {β = stage ((g x) .fst) (g x .snd)}
    (bd .snd .snd x) (stage-mem ((g x) .fst) (g x .snd))

private
  famOf : (k : ℕ) → Fin k → S
  famOf k i = prS (numS (toℕ i)) (relAt (toℕ i))

  famBnd : (k : ℕ) → Σ[ σ ∶ V♯ ] (IsOrd σ
         × ((i : Lift {ℓ-zero} {ℓ} (Fin k)) → (famOf k (lower i)) .fst ∈ᵗ Lset σ))
  famBnd k = smallStage (Lift {ℓ-zero} {ℓ} (Fin k)) (λ i → famOf k (lower i))

  famEq : (k : ℕ) (i : Fin k)
        → (famOf k i) .fst ≡ pr (# (toℕ i)) ((relAt (toℕ i)) .fst)
  famEq k i = prS-fst (numS (toℕ i)) (relAt (toℕ i))
            ∙ cong (λ t → pr t ((relAt (toℕ i)) .fst)) (numS-fst (toℕ i))

opaque
  approxSet : ℕ → S
  approxSet k = finSet k (λ i → (famOf k i) .fst)
    , FinOf.finSetL (famBnd k .fst) (famBnd k .snd .fst) k
        (λ i → (famOf k i) .fst) (λ i → famBnd k .snd .snd (lift i))

  approxSet-fst : (k : ℕ) → (approxSet k) .fst ≡ finSet k (λ i → (famOf k i) .fst)
  approxSet-fst k = refl

approx-mem-in : (k j : ℕ) → j < k
              → pr (# j) ((relAt j) .fst) ∈ᵗ (approxSet k) .fst
approx-mem-in k j hj =
  subst (λ t → t ∈ᵗ (approxSet k) .fst)
    (cong (λ i → pr (# i) ((relAt i) .fst)) (toℕ∘enum j hj))
    (subst (λ t → pr (# (toℕ (enum j hj))) ((relAt (toℕ (enum j hj))) .fst) ∈ᵗ t)
      (sym (approxSet-fst k))
      (finSet-in k (λ i → (famOf k i) .fst)
        (pr (# (toℕ (enum j hj))) ((relAt (toℕ (enum j hj))) .fst))
        ∣ enum j hj , famEq k (enum j hj) ∣♯))

approx-mem-out : (k : ℕ) (y : V♯) → y ∈ᵗ (approxSet k) .fst
               → ∥ Σ[ j ∶ ℕ ] ((j < k) × (y ≡ pr (# j) ((relAt j) .fst))) ∥♯[ ℓ ]
approx-mem-out k y h = map♯ named
  (finSet-out k (λ i → (famOf k i) .fst) y
    (subst (λ t → y ∈ᵗ t) (approxSet-fst k) h))
  where
  named : Σ[ i ∶ Fin k ] ((famOf k i) .fst ≡ y)
        → Σ[ j ∶ ℕ ] ((j < k) × (y ≡ pr (# j) ((relAt j) .fst)))
  named (i , q) = toℕ i , (toℕ<n i , (sym q ∙ famEq k i))

approxVals : (k : ℕ) → Values (approxSet k) k
approxVals k m hm u hu = recP (u .fst) ((relAt m) .fst) named
  (approx-mem-out k (pr (# m) (u .fst)) hu)
  where
  named : Σ[ j ∶ ℕ ] ((j < k) × (pr (# m) (u .fst) ≡ pr (# j) ((relAt j) .fst)))
        → u .fst ≡ (relAt m) .fst
  named (j , (hj , q)) = pr-inj q .snd
    ∙ cong (λ i → (relAt i) .fst) (sym (#-inj′ (pr-inj q .fst)))

approxEnts : (k : ℕ) → Entries (approxSet k) k
approxEnts k m hm = approx-mem-in k m hm
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (k : ℕ) {n : ℕ} (f a : Fin n) (γ : Vec S n)
         (qf : (lookup f γ) .fst ≡ (approxSet k) .fst)
         (qa : (lookup a γ) .fst ≡ # k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    onDom : (x : S)
          → (∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst) ∥♯[ ℓ ]
             → x .fst ∈ᵗ (lookup a γ) .fst)
          × (x .fst ∈ᵗ (lookup a γ) .fst
             → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst) ∥♯[ ℓ ])
    onDom x = fwd , bwd
      where
      fwd : ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst) ∥♯[ ℓ ]
          → x .fst ∈ᵗ (lookup a γ) .fst
      fwd = recΩ (x .fst ∈ (lookup a γ) .fst) atY
        where
        atY : Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)
            → x .fst ∈ᵗ (lookup a γ) .fst
        atY (y , p) = recΩ (x .fst ∈ (lookup a γ) .fst) named
          (approx-mem-out k (pr (x .fst) (y .fst))
            (subst (λ t → pr (x .fst) (y .fst) ∈ᵗ t) qf p))
          where
          named : Σ[ j ∶ ℕ ]
                    ((j < k) × (pr (x .fst) (y .fst) ≡ pr (# j) ((relAt j) .fst)))
                → x .fst ∈ᵗ (lookup a γ) .fst
          named (j , (hj , q)) = subst (λ t → x .fst ∈ᵗ t) (sym qa)
            (subst (λ t → t ∈ᵗ # k) (sym (pr-inj q .fst)) (#mono j k hj))

      bwd : x .fst ∈ᵗ (lookup a γ) .fst
          → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst) ∥♯[ ℓ ]
      bwd hx = map♯ named
        (∈#-elim k (x .fst) (subst (λ t → x .fst ∈ᵗ t) qa hx))
        where
        named : Σ[ j ∶ ℕ ] ((j < k) × (x .fst ≡ # j))
              → Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)
        named (j , (hj , q)) = relAt j
          , subst (λ t → pr (x .fst) ((relAt j) .fst) ∈ᵗ t) (sym qf)
              (subst (λ t → pr t ((relAt j) .fst) ∈ᵗ (approxSet k) .fst)
                (sym q) (approx-mem-in k j hj))

    onStep : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst
           → ⟨ (y ∷ x ∷ γ) ⊨ RelStepAt zero (suc zero) (sh2 f) ⟩♯
    onStep x y p = recΩ ((y ∷ x ∷ γ) ⊨ RelStepAt zero (suc zero) (sh2 f))
      named
      (approx-mem-out k (pr (x .fst) (y .fst))
        (subst (λ t → pr (x .fst) (y .fst) ∈ᵗ t) qf p))
      where
      named : Σ[ j ∶ ℕ ]
                ((j < k) × (pr (x .fst) (y .fst) ≡ pr (# j) ((relAt j) .fst)))
            → ⟨ (y ∷ x ∷ γ) ⊨ RelStepAt zero (suc zero) (sh2 f) ⟩♯
      named (j , (hj , q)) =
        rel-step zero (suc zero) (sh2 f) (y ∷ x ∷ γ) j (pr-inj q .fst)
          (λ i hi u hu → approxVals k i (<-trans hi hj) u
            (subst (λ t → pr (# i) (u .fst) ∈ᵗ t) qf hu))
          (λ i hi → subst (λ t → pr (# i) ((relAt i) .fst) ∈ᵗ t) (sym qf)
            (approxEnts k i (<-trans hi hj)))
          (pr-inj q .snd)

  approxSet-approx : ⟨ γ ⊨ ApproxAt f a ⟩♯
  approxSet-approx = ApproxAt-in f a γ (domAt-intro f a γ onDom) onStep
```

</div>
</details>

```agda
relAt-graph : ∀ {n} (v b : Fin n) (γ : Vec S n) (k : ℕ)
            → (lookup b γ) .fst ≡ # k → (lookup v γ) .fst ≡ (relAt k) .fst
            → ⟨ γ ⊨ RelGraphAt v b ⟩♯
relAt-graph v b γ k qb qv = RelGraph-in v b γ (approxSet k)
  (approxSet-approx k zero (suc b) (approxSet k ∷ γ) refl qb)
  (rel-step (suc v) (suc b) zero (approxSet k ∷ γ) k qb
    (approxVals k) (approxEnts k) qv)
```

```agda
private
  famBuild : (φ : Formula S 2) → φ ≡ PairRelGraphAt zero (suc zero)
           → Σ[ h ∶ S ]
               ( ((k : ℕ) → pr (# k) ((relAt k) .fst) ∈ᵗ h .fst)
               × ((cS rS : S) (k : ℕ) → cS .fst ≡ # k
                  → pr (cS .fst) (rS .fst) ∈ᵗ h .fst → rS .fst ≡ (relAt k) .fst) )
  famBuild φ qφ = r .fst .fst , (inFam , outFam)
    where
    fc : (c : S) → ⟨ c ∈ˢ ωʟ ⟩♯
       → isContr (Σ[ y ∶ S ] ⟨ (y ∷ c ∷ []) ⊨ φ ⟩♯)
    fc c c∈ = mereFunct φ c (map♯ atK (ω→ c∈))
      where
      atK : Σ[ j ∶ ℕ ] (c .fst ≡ # j)
          → Σ[ y ∶ S ] ( ⟨ (y ∷ c ∷ []) ⊨ φ ⟩♯
                       × ((y' : S) → ⟨ (y' ∷ c ∷ []) ⊨ φ ⟩♯ → y' ≡ y) )
      atK (j , qc) = prS c (relAt j) , (holds , only)
        where
        holds : ⟨ (prS c (relAt j) ∷ c ∷ []) ⊨ φ ⟩♯
        holds = PairRelGraph-in zero (suc zero)
          (prS c (relAt j) ∷ c ∷ []) φ qφ (relAt j)
          (prS-fst c (relAt j))
          (relAt-graph zero (sh2 zero)
            (relAt j ∷ prS c (relAt j) ∷ c ∷ [])
            j qc refl)

        only : (y' : S) → ⟨ (y' ∷ c ∷ []) ⊨ φ ⟩♯ → y' ≡ prS c (relAt j)
        only y' h = Σ≡Prop (λ t → (isL t) .snd)
          (recP (y' .fst) ((prS c (relAt j)) .fst) read
            (PairRelGraph-out zero (suc zero) (y' ∷ c ∷ []) φ qφ h))
          where
          read : PairOf zero (suc zero) (y' ∷ c ∷ []) φ qφ
               → y' .fst ≡ (prS c (relAt j)) .fst
          read (z , (q , hg)) =
              q
            ∙ cong (pr (c .fst))
                (rel-only zero (sh2 zero) (z ∷ y' ∷ c ∷ []) j qc hg)
            ∙ sym (prS-fst c (relAt j))

    r : isContr (SetOf (λ y → ∃̃[ c ∶ S ] (c ∈ˢ ωʟ) ∧̃ ((y ∷ c ∷ []) ⊨ φ)))
    r = hasReplacementL ωʟ φ fc

    inFam : (k : ℕ) → pr (# k) ((relAt k) .fst) ∈ᵗ (r .fst .fst) .fst
    inFam k = subst (λ t → t ∈ᵗ (r .fst .fst) .fst) qe
      (subst ⟨_⟩♯ (sym (r .fst .snd (prS (numS k) (relAt k))))
        ∣ numS k , (inω , holds) ∣♯)
      where
      qe : (prS (numS k) (relAt k)) .fst ≡ pr (# k) ((relAt k) .fst)
      qe = prS-fst (numS k) (relAt k)
         ∙ cong (λ t → pr t ((relAt k) .fst)) (numS-fst k)

      inω : ⟨ numS k ∈ˢ ωʟ ⟩♯
      inω = subst (λ t → t ∈ᵗ ω) (sym (numS-fst k)) (#∈ω k)

      holds : ⟨ (prS (numS k) (relAt k) ∷ numS k ∷ []) ⊨ φ ⟩♯
      holds = PairRelGraph-in zero (suc zero)
        (prS (numS k) (relAt k) ∷ numS k ∷ []) φ qφ (relAt k)
        (prS-fst (numS k) (relAt k))
        (relAt-graph zero (sh2 zero)
          (relAt k ∷ prS (numS k) (relAt k) ∷ numS k ∷ []) k (numS-fst k) refl)

    outFam : (cS rS : S) (k : ℕ) → cS .fst ≡ # k
           → pr (cS .fst) (rS .fst) ∈ᵗ (r .fst .fst) .fst
           → rS .fst ≡ (relAt k) .fst
    outFam cS rS k qc h =
      recP (rS .fst) ((relAt k) .fst) atD
        (subst ⟨_⟩♯ (r .fst .snd (prS cS rS))
          (subst (λ t → t ∈ᵗ (r .fst .fst) .fst) (sym (prS-fst cS rS)) h))
      where
      atD : Σ[ d ∶ S ] ( ⟨ d ∈ˢ ωʟ ⟩♯ × ⟨ (prS cS rS ∷ d ∷ []) ⊨ φ ⟩♯ )
          → rS .fst ≡ (relAt k) .fst
      atD (d , (d∈ , hp)) = recP (rS .fst) ((relAt k) .fst) read
        (PairRelGraph-out zero (suc zero) (prS cS rS ∷ d ∷ []) φ qφ hp)
        where
        read : PairOf zero (suc zero) (prS cS rS ∷ d ∷ []) φ qφ
             → rS .fst ≡ (relAt k) .fst
        read (z , (q , hg)) = pr-inj q' .snd
          ∙ rel-only zero (sh2 zero) (z ∷ prS cS rS ∷ d ∷ []) k qd hg
          where
          q' : pr (cS .fst) (rS .fst) ≡ pr (d .fst) (z .fst)
          q' = sym (prS-fst cS rS) ∙ q
          qd : d .fst ≡ # k
          qd = sym (pr-inj q' .fst) ∙ qc

opaque
  beforeFam : S
  beforeFam = famBuild (PairRelGraphAt zero (suc zero)) refl .fst

  beforeFam-in : (k : ℕ) → pr (# k) ((relAt k) .fst) ∈ᵗ beforeFam .fst
  beforeFam-in = famBuild (PairRelGraphAt zero (suc zero)) refl .snd .fst

  beforeFam-out : (cS rS : S) (k : ℕ) → cS .fst ≡ # k
                → pr (cS .fst) (rS .fst) ∈ᵗ beforeFam .fst
                → rS .fst ≡ (relAt k) .fst
  beforeFam-out = famBuild (PairRelGraphAt zero (suc zero)) refl .snd .snd
```

```agda
opaque
  BeforeAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  BeforeAt b x y =
    ∃̇ ( appC beforeFam (suc b) zero ∧̇ appAt zero (suc x) (suc y) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (b x y : Fin n) (γ : Vec S n) (m : ℕ)
         (qb : (lookup b γ) .fst ≡ # m)
         (hx : (lookup x γ) .fst ∈ᵗ finiteStage m)
         (hy : (lookup y γ) .fst ∈ᵗ finiteStage m) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Goal : Type (ℓ-suc ℓ)
    Goal = ⟨ before m ((lookup x γ) .fst) ((lookup y γ) .fst) ⟩

    AtR : Type (ℓ-suc ℓ)
    AtR = Σ[ r ∶ S ]
      ( ⟨ (r ∷ γ) ⊨ appC beforeFam (suc b) zero ⟩♯
      × ⟨ (r ∷ γ) ⊨ appAt zero (suc x) (suc y) ⟩♯ )

    atR : AtR → Goal
    atR (r , (happ , hmem)) =
      relAt-rep m ((lookup x γ) .fst) ((lookup y γ) .fst) hx hy
        (subst (λ t → pr ((lookup x γ) .fst) ((lookup y γ) .fst) ∈ᵗ t) qr
          (subst ⟨_⟩♯ (appAt-adequate zero (suc x) (suc y) (r ∷ γ)) hmem))
      where
      hf : pr ((lookup b γ) .fst) (r .fst) ∈ᵗ beforeFam .fst
      hf = subst ⟨_⟩♯ (appC-adequate beforeFam (suc b) zero (r ∷ γ)) happ

      qr : r .fst ≡ (relAt m) .fst
      qr = beforeFam-out (lookup b γ) r m qb hf

  opaque
    unfolding BeforeAt

    BeforeAt-out : ⟨ γ ⊨ BeforeAt b x y ⟩♯
                 → ⟨ before m ((lookup x γ) .fst) ((lookup y γ) .fst) ⟩
    BeforeAt-out h =
      rec♯ (before m ((lookup x γ) .fst) ((lookup y γ) .fst))
        (nullBefore m ((lookup x γ) .fst) ((lookup y γ) .fst)) atR h

    BeforeAt-in : ⟨ before m ((lookup x γ) .fst) ((lookup y γ) .fst) ⟩
                → ⟨ γ ⊨ BeforeAt b x y ⟩♯
    BeforeAt-in h = ∣ relAt m , (happ , hmem) ∣♯
      where
      happ : ⟨ (relAt m ∷ γ) ⊨ appC beforeFam (suc b) zero ⟩♯
      happ = subst ⟨_⟩♯
        (sym (appC-adequate beforeFam (suc b) zero (relAt m ∷ γ)))
        (subst (λ t → pr t ((relAt m) .fst) ∈ᵗ beforeFam .fst) (sym qb)
          (beforeFam-in m))

      hmem : ⟨ (relAt m ∷ γ) ⊨ appAt zero (suc x) (suc y) ⟩♯
      hmem = subst ⟨_⟩♯
        (sym (appAt-adequate zero (suc x) (suc y) (relAt m ∷ γ)))
        (relAt-fill m ((lookup x γ) .fst) ((lookup y γ) .fst) hx hy h)
```

</div>
</details>

```agda
private module CodeOrder = Described BeforeAt BeforeAt-in BeforeAt-out

open CodeOrder public using ( codeOrder; codeOrder-fill; codeOrder-rep )
```
