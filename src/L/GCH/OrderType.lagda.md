```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Constructing order types inside `L`
<!--zh-->
# 在 `L` 内部构造序型
<!--ja-->
# `L` の内部で順序型を構成する
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter constructs order types inside the constructible universe: a well-founded relation coded there is collapsed onto ordinals, the exact range of the collapse (`otL`{.Agda}) and the graph of the collapse (`colTable`{.Agda}) are collected as sets, and the graph is a coded injection of the original domain into that range once trichotomy holds (`Code`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙内部构造序型：把其中编码的良基关系塌缩到序数上，将塌缩的精确值域 (`otL`{.Agda}) 与塌缩的图 (`colTable`{.Agda}) 分别收集为集合；当三分法成立时，这张图便是从原定义域到该值域的编码单射 (`Code`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能宇宙の内部で順序型を構成する。そこで符号化された整礎関係を順序数へ崩壊させ、崩壊の正確な値域 (`otL`{.Agda}) と崩壊のグラフ (`colTable`{.Agda}) をそれぞれ集合として集める。三分法が成り立つとき、このグラフは元の領域からその値域への符号化された単射になる (`Code`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.OrderType {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯; map♯ )
open import Base.InternalClassical using ( module Classical )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sep; trunc; 𝒮ᵥ; extensionalV; ∈-irrefl; nullPath )
open import V.Presentation {ℓ} Ωr
  using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj; _∈ₛ_; ∈∈ₛ )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj )
open import V.Constructions {ℓ} Ωr using ( sucV )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; Lset→isL; nullPathL )
open import L.Ordinal {ℓ} Ωr using ( suc-ord )
open import L.Ordinal.Stages {ℓ} Ωr using ( ord∈Lset-suc )
open import L.Recursion {ℓ} Ωr using ( Recursion; module Of; mereFunct )
open import L.Recursion.Graph {ℓ} Ωr
  using () renaming ( module Graph to RecursionGraph )
open import L.Coding.Model {ℓ} Ωr
  using ( appAt; appAt-adequate; appC; appC-adequate; prʟ; prʟ-fst; svAt; domAt )
open import L.Coding.Expressions {ℓ} Ωr using ( module PairExpression )
open import L.Coding.Injection {ℓ} Ωr using ( injAt; injAt-in )
open import L.Cardinal {ℓ} Ωr using ( InjCode; InjL )
open import L.DefinableInjection {ℓ} Ωr using ( DefinableMap ) renaming ( module Inj to DefinableInj )
open import L.Mostowski {ℓ} Ωr using ( module Mostowski )
open import L.Recursion.Graph {ℓ} Ωr public using ( module PairFo )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_; isSetS )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (ΩResizing→Resizing Ωr) using ( byCases )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
Holds : S → S → S → Type (ℓ-suc ℓ)
Holds F x y = pr (x .fst) (y .fst) ∈ᵗ F .fst
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Collapse (D R : S)
                (Rsub : (y x : S) → Holds R y x
                      → (y .fst ∈ᵗ D .fst) × (x .fst ∈ᵗ D .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem x = x .fst ∈ᵗ D .fst

  isPropMem : (x : S) → isProp (Mem x)
  isPropMem x = (x .fst ∈ D .fst) .fst .snd

  Dom : Type ℓ
  Dom = ⟪ D .fst ⟫

  ↪ : Dom → V♯
  ↪ = ⟪ D .fst ⟫↪

  up : Dom → S
  up m = ↪ m , isL-trans {x = D .fst} {y = ↪ m} (member (D .fst) m) (D .snd)

  up-mem : (m : Dom) → Mem (up m)
  up-mem m = member (D .fst) m

  Dom≡ : {a b : Dom} → ↪ a ≡ ↪ b → a ≡ b
  Dom≡ {a} {b} e = ↪-inj {v = D .fst} {m = a} {n = b} e

  toDom : (x : S) → Mem x → Dom
  toDom x mx = ∈-asFiber mx .fst

  toDom-val : (x : S) (mx : Mem x) → ↪ (toDom x mx) ≡ x .fst
  toDom-val x mx = ∈-asFiber mx .snd

  opaque
    _≺_ : Dom → Dom → Type ℓ
    a ≺ b = ⟨ pr (↪ a) (↪ b) ∈ₛ R .fst ⟩

    isProp≺ : (a b : Dom) → isProp (a ≺ b)
    isProp≺ a b = (pr (↪ a) (↪ b) ∈ₛ R .fst) .snd

    ≺-in : (a b : Dom) → Holds R (up a) (up b) → a ≺ b
    ≺-in a b = ∈∈ₛ {a = pr (↪ a) (↪ b)} {b = R .fst} .fst

    ≺-out : (a b : Dom) → a ≺ b → Holds R (up a) (up b)
    ≺-out a b = ∈∈ₛ {a = pr (↪ a) (↪ b)} {b = R .fst} .snd

    null≺ : (r p : Dom) → isNull ℓ ((r ≺ p) , isProp≺ r p)
    null≺ r p P d f = ≺-in r p ((pr (↪ r) (↪ p) ∈ R .fst) .snd P d λ q → ≺-out r p (f q))

  module W = Sheafified _≺_ ℓ using ( WellFounded♯; induction )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Col (wf : W.WellFounded♯)
             (≺-trans : {a b c : Dom} → a ≺ b → b ≺ c → a ≺ c) where
```
</summary>
<div class="submodule-fold-content">

```agda
    open Mostowski Dom _≺_ wf ≺-trans public
      using ( col; col-eq; col-in; col-out; col-ord )

    opaque
      col-isL : (p : Dom) → ⟨ isL (col p) ⟩
      col-isL p = Lset→isL (sucV (col p)) (suc-ord (col-ord p)) (col p)
                    (ord∈Lset-suc (col p) (col-ord p))

    colʟ : Dom → S
    colʟ p = col p , col-isL p
```

</div>
</details>

</div>
</details>

```agda
Complete : S → S → S → Type (ℓ-suc ℓ)
Complete F R x = (y : S) → Holds R y x → ∥ Σ[ u ∶ S ] Holds F y u ∥♯[ ℓ ]

Src : S → S → S → S → Type (ℓ-suc ℓ)
Src F R x w = ∥ Σ[ y ∶ S ] (Holds R y x × Holds F y w) ∥♯[ ℓ ]

ValueIs : S → S → S → S → Type (ℓ-suc ℓ)
ValueIs F R x v = (w : S) → ((w .fst ∈ᵗ v .fst) → Src F R x w)
                          × (Src F R x w → (w .fst ∈ᵗ v .fst))

Correct : S → S → Type (ℓ-suc ℓ)
Correct F R = (x v : S) → Holds F x v → Complete F R x × ValueIs F R x v
```

```agda
opaque
  completeAt : ∀ {n} → Fin n → S → Fin n → Formula S n
  completeAt f R x =
    ∀̇ ( appC R zero (suc x)
      ⇒̇ ∃̇ (appAt (suc (suc f)) (suc zero) zero) )

  complete-out : ∀ {n} (f : Fin n) (R : S) (x : Fin n) (γ : Vec S n)
               → ⟨ γ ⊨ completeAt f R x ⟩♯
               → Complete (lookup f γ) R (lookup x γ)
  complete-out f R x γ h y p = map♯
    (λ { (u , q) → u , subst ⟨_⟩♯ (appAt-adequate (suc (suc f)) (suc zero) zero (u ∷ y ∷ γ)) q })
    (h y (subst ⟨_⟩♯ (sym (appC-adequate R zero (suc x) (y ∷ γ))) p))

  complete-in : ∀ {n} (f : Fin n) (R : S) (x : Fin n) (γ : Vec S n)
              → Complete (lookup f γ) R (lookup x γ)
              → ⟨ γ ⊨ completeAt f R x ⟩♯
  complete-in f R x γ h y p = map♯
    (λ { (u , q) → u , subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc f)) (suc zero) zero (u ∷ y ∷ γ))) q })
    (h y (subst ⟨_⟩♯ (appC-adequate R zero (suc x) (y ∷ γ)) p))

opaque
  srcAt : ∀ {n} → Fin n → S → Fin n → Fin n → Formula S n
  srcAt f R x w = ∃̇ ( appC R zero (suc x) ∧̇ appAt (suc f) zero (suc w) )

  src-out : ∀ {n} (f : Fin n) (R : S) (x w : Fin n) (γ : Vec S n)
          → ⟨ γ ⊨ srcAt f R x w ⟩♯
          → Src (lookup f γ) R (lookup x γ) (lookup w γ)
  src-out f R x w γ = map♯ (λ { (y , (p , q)) → y
    , ( subst ⟨_⟩♯ (appC-adequate R zero (suc x) (y ∷ γ)) p
      , subst ⟨_⟩♯ (appAt-adequate (suc f) zero (suc w) (y ∷ γ)) q ) })

  src-in : ∀ {n} (f : Fin n) (R : S) (x w : Fin n) (γ : Vec S n)
         → Src (lookup f γ) R (lookup x γ) (lookup w γ)
         → ⟨ γ ⊨ srcAt f R x w ⟩♯
  src-in f R x w γ = map♯ (λ { (y , (p , q)) → y
    , ( subst ⟨_⟩♯ (sym (appC-adequate R zero (suc x) (y ∷ γ))) p
      , subst ⟨_⟩♯ (sym (appAt-adequate (suc f) zero (suc w) (y ∷ γ))) q ) })

opaque
  unfolding srcAt
  valueAt : ∀ {n} → Fin n → S → Fin n → Fin n → Formula S n
  valueAt f R x v =
    ∀̇ ( ((var zero ∈̇ var (suc v)) ⇒̇ srcAt (suc f) R (suc x) zero)
      ∧̇ (srcAt (suc f) R (suc x) zero ⇒̇ (var zero ∈̇ var (suc v))) )

  value-out : ∀ {n} (f : Fin n) (R : S) (x v : Fin n) (γ : Vec S n)
            → ⟨ γ ⊨ valueAt f R x v ⟩♯
            → ValueIs (lookup f γ) R (lookup x γ) (lookup v γ)
  value-out f R x v γ h w =
      (λ w∈ → src-out (suc f) R (suc x) zero (w ∷ γ) (h w .fst w∈))
    , (λ s → h w .snd (src-in (suc f) R (suc x) zero (w ∷ γ) s))

  value-in : ∀ {n} (f : Fin n) (R : S) (x v : Fin n) (γ : Vec S n)
           → ValueIs (lookup f γ) R (lookup x γ) (lookup v γ)
           → ⟨ γ ⊨ valueAt f R x v ⟩♯
  value-in f R x v γ h w =
      (λ w∈ → src-in (suc f) R (suc x) zero (w ∷ γ) (h w .fst w∈))
    , (λ s → h w .snd (src-out (suc f) R (suc x) zero (w ∷ γ) s))

opaque
  unfolding completeAt valueAt
  correctAt : ∀ {n} → Fin n → S → Formula S n
  correctAt f R =
    ∀̇ (∀̇ ( appAt (suc (suc f)) (suc zero) zero
          ⇒̇ ( completeAt (suc (suc f)) R (suc zero)
            ∧̇ valueAt (suc (suc f)) R (suc zero) zero ) ))

  correct-out : ∀ {n} (f : Fin n) (R : S) (γ : Vec S n)
              → ⟨ γ ⊨ correctAt f R ⟩♯ → Correct (lookup f γ) R
  correct-out f R γ h x v p =
    let (c , w) = h x v (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc f)) (suc zero) zero (v ∷ x ∷ γ))) p)
    in complete-out (suc (suc f)) R (suc zero) (v ∷ x ∷ γ) c
     , value-out (suc (suc f)) R (suc zero) zero (v ∷ x ∷ γ) w

  correct-in : ∀ {n} (f : Fin n) (R : S) (γ : Vec S n)
             → Correct (lookup f γ) R → ⟨ γ ⊨ correctAt f R ⟩♯
  correct-in f R γ h x v p =
    let (c , w) = h x v (subst ⟨_⟩♯ (appAt-adequate (suc (suc f)) (suc zero) zero (v ∷ x ∷ γ)) p)
    in complete-in (suc (suc f)) R (suc zero) (v ∷ x ∷ γ) c
     , value-in (suc (suc f)) R (suc zero) zero (v ∷ x ∷ γ) w
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ColFo (R : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  opaque
    unfolding correctAt
    colFo : Formula S 2
    colFo = ∃̇ ( correctAt zero R
              ∧̇ appAt zero (suc (suc zero)) (suc zero) )

    colFo-out : (z p : S) → ⟨ (z ∷ p ∷ []) ⊨ colFo ⟩♯
              → ∥ Σ[ F ∶ S ] (Correct F R × Holds F p z) ∥♯[ ℓ ]
    colFo-out z p = map♯ (λ { (F , (hc , ha)) → F
      , ( correct-out zero R (F ∷ z ∷ p ∷ []) hc
        , subst ⟨_⟩♯ (appAt-adequate zero (suc (suc zero)) (suc zero)
            (F ∷ z ∷ p ∷ [])) ha ) })

    colFo-in : (z p F : S) → Correct F R → Holds F p z
             → ⟨ (z ∷ p ∷ []) ⊨ colFo ⟩♯
    colFo-in z p F hc hp = ∣ F
      , ( correct-in zero R (F ∷ z ∷ p ∷ []) hc
        , subst ⟨_⟩♯ (sym (appAt-adequate zero (suc (suc zero)) (suc zero)
            (F ∷ z ∷ p ∷ []))) hp ) ∣♯
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Internal (D R : S)
                (Rsub : (y x : S) → Holds R y x
                      → (y .fst ∈ᵗ D .fst) × (x .fst ∈ᵗ D .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Collapse D R Rsub public
  module CF = ColFo R using ( colFo; colFo-in; colFo-out )
  module PF = PairFo CF.colFo using ( pair-in; pair-out; pairFo )

  up-toDom : (q : S) (mq : Mem q) → up (toDom q mq) ≡ q
  up-toDom q mq = Σ≡Prop (λ v → (isL v) .snd) (toDom-val q mq)

  colFo-at : (v : S) {x y : S} → x ≡ y
           → ⟨ (v ∷ x ∷ []) ⊨ CF.colFo ⟩♯ → ⟨ (v ∷ y ∷ []) ⊨ CF.colFo ⟩♯
  colFo-at v e = subst (λ t → ⟨ (v ∷ t ∷ []) ⊨ CF.colFo ⟩♯) e
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Graph (wf : W.WellFounded♯)
               (≺-trans : {a b c : Dom} → a ≺ b → b ≺ c → a ≺ c) where
```
</summary>
<div class="submodule-fold-content">

```agda
    open Col wf ≺-trans public

    ≺-irrefl : (a : Dom) → a ≺ a → ⊥₀
    ≺-irrefl = W.induction wf Irr (λ a P d f h → d λ p → f p h) (λ a rec h → rec a h h)
      where
      Irr : Dom → hProp ℓ
      Irr a = (a ≺ a → ⊥₀) , isPropΠ λ _ → isProp⊥

    correct-val : (F : S) → Correct F R → (a : Dom) (v : S)
                → Holds F (up a) v → v .fst ≡ col a
    correct-val F hc = W.induction wf Val nullVal go
      where
      Val : Dom → hProp (ℓ-suc ℓ)
      Val a = ((v : S) → Holds F (up a) v → v .fst ≡ col a)
            , isPropΠ λ v → isPropΠ λ _ → trunc (v .fst) (col a)

      nullVal : (a : Dom) → isNull ℓ (Val a)
      nullVal a P d f v h = sep P d (v .fst) (col a) λ p → f p v h

      go : (a : Dom) → ((b : Dom) → b ≺ a → (v : S) → Holds F (up b) v → v .fst ≡ col b)
         → (v : S) → Holds F (up a) v → v .fst ≡ col a
      go a IH v hv = extensionalV {a = v .fst} {b = col a} (λ w → hProp♯≡ (fwd w) (bwd w))
        where
        cmp : Complete F R (up a)
        cmp = hc (up a) v hv .fst

        val : ValueIs F R (up a) v
        val = hc (up a) v hv .snd

        fwd : (w : V♯) → w ∈ᵗ v .fst → w ∈ᵗ col a
        fwd w w∈ = rec♯ ((w ∈ col a) .fst) ((w ∈ col a) .snd) read (val wS .fst w∈)
          where
          wS : S
          wS = w , isL-trans {x = v .fst} {y = w} w∈ (v .snd)

          read : Σ[ y ∶ S ] (Holds R y (up a) × Holds F y wS) → w ∈ᵗ col a
          read (y , (ry , fy)) = subst (_∈ᵗ col a) (sym e) (col-in a b b≺a)
            where
            my : Mem y
            my = Rsub y (up a) ry .fst

            b : Dom
            b = toDom y my

            b≺a : b ≺ a
            b≺a = ≺-in b a (subst (λ t → pr t (↪ a) ∈ᵗ R .fst) (sym (toDom-val y my)) ry)

            e : w ≡ col b
            e = IH b b≺a wS (subst (λ t → pr t w ∈ᵗ F .fst) (sym (toDom-val y my)) fy)

        bwd : (w : V♯) → w ∈ᵗ col a → w ∈ᵗ v .fst
        bwd w w∈ = rec♯ ((w ∈ v .fst) .fst) ((w ∈ v .fst) .snd) read (col-out a w w∈)
          where
          wS : S
          wS = w , isL-trans {x = col a} {y = w} w∈ (col-isL a)

          read : Σ[ r ∶ Dom ] ((r ≺ a) × (col r ≡ w)) → w ∈ᵗ v .fst
          read (r , (ra , e)) = rec♯ ((w ∈ v .fst) .fst) ((w ∈ v .fst) .snd) inner
            (cmp (up r) (≺-out r a ra))
            where
            inner : Σ[ u ∶ S ] Holds F (up r) u → w ∈ᵗ v .fst
            inner (u , fu) = val wS .snd
              ∣ up r , (≺-out r a ra , subst (λ t → pr (↪ r) t ∈ᵗ F .fst) (IH r ra u fu ∙ e) fu) ∣♯

    colFo-val : (q : S) (mq : Mem q) (v : S) → ⟨ (v ∷ q ∷ []) ⊨ CF.colFo ⟩♯
              → v .fst ≡ col (toDom q mq)
    colFo-val q mq v h = rec♯ ((v .fst ≡ col (toDom q mq)) , trunc _ _)
      (nullPath (v .fst) (col (toDom q mq)))
      (λ { (F , (hc , hv)) → correct-val F hc (toDom q mq) v
             (subst (λ t → pr t (v .fst) ∈ᵗ F .fst) (sym (toDom-val q mq)) hv) })
      (CF.colFo-out v q h)

    module Approx (a : Dom)
                  (IH : (b : Dom) → b ≺ a → ⟨ (colʟ b ∷ up b ∷ []) ⊨ CF.colFo ⟩♯) where
      ea : S
      ea = prʟ (up a) (colʟ a)

      Body : S → S → Type (ℓ-suc ℓ)
      Body z q =
          (Holds R q (up a)
             × ∥ Σ[ v ∶ S ] ((z .fst ≡ pr (q .fst) (v .fst)) × ⟨ (v ∷ q ∷ []) ⊨ CF.colFo ⟩♯) ∥♯[ ℓ ])
        ⊎ ((Holds R q (up a) → ⊥₀) × (z .fst ≡ ea .fst))

      module PE = PairExpression

      image : PE.Expr 2
      image = PE.pair (PE.slot (suc zero)) (PE.literal (up a))

      opaque
        ψ : Formula S 2
        ψ = (PE.member image (con R) ∧̇ PF.pairFo)
          ∨̇ ((¬̇ PE.member image (con R)) ∧̇ (var zero ≐ con ea))

        ψ-out : (z q : S) → ⟨ (z ∷ q ∷ []) ⊨ ψ ⟩♯ → ∥ Body z q ∥♯[ ℓ ]
        ψ-out z q = map♯
          (λ { (inl (h1 , h2)) → inl (PE.member-out image (con R) (z ∷ q ∷ []) h1
                                         , PF.pair-out z q h2)
             ; (inr (h1 , h2)) → inr
                 ((λ k → lower (h1 (PE.member-in image (con R) (z ∷ q ∷ []) k))) , h2) })

        ψ-in : (z q : S) → Body z q → ⟨ (z ∷ q ∷ []) ⊨ ψ ⟩♯
        ψ-in z q (inl (h1 , hv)) = rec♯ (((z ∷ q ∷ []) ⊨ ψ) .fst) (((z ∷ q ∷ []) ⊨ ψ) .snd)
          (λ { (v , (e , hc)) → ∣ inl (PE.member-in image (con R) (z ∷ q ∷ []) h1
                                     , PF.pair-in z q v e hc) ∣♯ }) hv
        ψ-in z q (inr (h1 , e)) =
          ∣ inr ((λ k → lift (h1 (PE.member-out image (con R) (z ∷ q ∷ []) k))) , e) ∣♯

      private
        b≺a-of : (q : S) (mq : Mem q) → Holds R q (up a) → toDom q mq ≺ a
        b≺a-of q mq h = ≺-in (toDom q mq) a
          (subst (λ t → pr t (↪ a) ∈ᵗ R .fst) (sym (toDom-val q mq)) h)

        IHq : (q : S) (mq : Mem q) → toDom q mq ≺ a
            → ⟨ (colʟ (toDom q mq) ∷ q ∷ []) ⊨ CF.colFo ⟩♯
        IHq q mq k = colFo-at (colʟ (toDom q mq)) (up-toDom q mq) (IH (toDom q mq) k)

        fc : (q : S) → ⟨ q ∈ˢ D ⟩♯ → isContr (Σ[ z ∶ S ] ⟨ (z ∷ q ∷ []) ⊨ ψ ⟩♯)
        fc q mq = mereFunct ψ q
          (byCases ((pr (q .fst) (↪ a) ∈ R .fst) .fst) Unique (isNull∥∥♯ _) inR outR)
          where
          b : Dom
          b = toDom q mq

          zb : S
          zb = prʟ q (colʟ b)

          Unique : hProp (ℓ-suc ℓ)
          Unique = ∥ Σ[ z ∶ S ] (⟨ (z ∷ q ∷ []) ⊨ ψ ⟩♯
                                × ((z' : S) → ⟨ (z' ∷ q ∷ []) ⊨ ψ ⟩♯ → z' ≡ z)) ∥♯ₚ[ ℓ ]

          inR : Holds R q (up a) → ⟨ Unique ⟩
          inR h = ∣ zb
            , ( ψ-in zb q (inl (h , ∣ colʟ b , (prʟ-fst q (colʟ b) , IHq q mq (b≺a-of q mq h)) ∣♯))
              , λ z' hz' → rec♯ ((z' ≡ zb) , isSetS z' zb) (nullPathL z' zb)
                  (λ { (inl (_ , hv)) → rec♯ ((z' ≡ zb) , isSetS z' zb) (nullPathL z' zb)
                         (λ { (v , (e , hcol)) → Σ≡Prop (λ w → (isL w) .snd)
                                (e ∙ cong (pr (q .fst)) (colFo-val q mq v hcol) ∙ sym (prʟ-fst q (colʟ b))) })
                         hv
                     ; (inr (nh , _)) → ⊥₀-rec (nh h) })
                  (ψ-out z' q hz') ) ∣♯

          outR : (Holds R q (up a) → ⊥₀) → ⟨ Unique ⟩
          outR nh = ∣ ea
            , ( ψ-in ea q (inr (nh , refl))
              , λ z' hz' → rec♯ ((z' ≡ ea) , isSetS z' ea) (nullPathL z' ea)
                  (λ { (inl (h , _)) → ⊥₀-rec (nh h)
                     ; (inr (_ , e)) → Σ≡Prop (λ w → (isL w) .snd) e })
                  (ψ-out z' q hz') ) ∣♯

        module T = Of (record { dom = D ; graph = ψ ; funct = fc }) using ( table; table-in; table-out )

      Fa : S
      Fa = T.table

      Below : Dom → Type ℓ
      Below b = (b ≺ a) ⊎ (b ≡ a)

      Fa-in : (b : Dom) → Below b → Holds Fa (up b) (colʟ b)
      Fa-in b k = subst (_∈ᵗ Fa .fst) (prʟ-fst (up b) (colʟ b))
        (T.table-in (up b) (prʟ (up b) (colʟ b)) (up-mem b) (ψ-in _ (up b) (bodyOf k)))
        where
        bodyOf : Below b → Body (prʟ (up b) (colʟ b)) (up b)
        bodyOf (inl k) = inl (≺-out b a k , ∣ colʟ b , (prʟ-fst (up b) (colʟ b) , IH b k) ∣♯)
        bodyOf (inr e) = inr
          ( (λ h → ≺-irrefl a (≺-in a a (subst (λ t → Holds R (up t) (up a)) e h)))
          , prʟ-fst (up b) (colʟ b) ∙ cong (λ t → pr (↪ t) (col t)) e ∙ sym (prʟ-fst (up a) (colʟ a)) )

      Fa-out : (y : S) → ⟨ y ∈ˢ Fa ⟩♯
             → ∥ Σ[ b ∶ Dom ] (Below b × (y .fst ≡ pr (↪ b) (col b))) ∥♯[ ℓ ]
      Fa-out y hy = rec♯ ∥ Σ[ b ∶ Dom ] (Below b × (y .fst ≡ pr (↪ b) (col b))) ∥♯ₚ[ ℓ ]
        (isNull∥∥♯ _) step (T.table-out y hy)
        where
        step : Σ[ q ∶ S ] ((q .fst ∈ᵗ D .fst) × ⟨ (y ∷ q ∷ []) ⊨ ψ ⟩♯)
             → ∥ Σ[ b ∶ Dom ] (Below b × (y .fst ≡ pr (↪ b) (col b))) ∥♯[ ℓ ]
        step (q , (mq , hψ)) = rec♯ ∥ Σ[ b ∶ Dom ] (Below b × (y .fst ≡ pr (↪ b) (col b))) ∥♯ₚ[ ℓ ]
          (isNull∥∥♯ _)
          (λ { (inl (h , hv)) → map♯
                 (λ { (v , (e , hcol)) → toDom q mq
                    , (inl (b≺a-of q mq h)
                      , e ∙ cong₂ pr (sym (toDom-val q mq)) (colFo-val q mq v hcol)) })
                 hv
             ; (inr (_ , e)) → ∣ a , (inr refl , e ∙ prʟ-fst (up a) (colʟ a)) ∣♯ })
          (ψ-out y q hψ)

      Fa-pair : (x v : S) → Holds Fa x v
              → ∥ Σ[ b ∶ Dom ] (Below b × (↪ b ≡ x .fst) × (col b ≡ v .fst)) ∥♯[ ℓ ]
      Fa-pair x v h = map♯ step
        (Fa-out (prʟ x v) (subst (_∈ᵗ Fa .fst) (sym (prʟ-fst x v)) h))
        where
        step : Σ[ b ∶ Dom ] (Below b × ((prʟ x v) .fst ≡ pr (↪ b) (col b)))
             → Σ[ b ∶ Dom ] (Below b × (↪ b ≡ x .fst) × (col b ≡ v .fst))
        step (b , (k , e)) = b , (k , sym (q .fst) , sym (q .snd))
          where
          q : (x .fst ≡ ↪ b) × (v .fst ≡ col b)
          q = pr-inj (sym (prʟ-fst x v) ∙ e)

      below-trans : {c b : Dom} → c ≺ b → Below b → c ≺ a
      below-trans cb (inl k) = ≺-trans cb k
      below-trans {c} cb (inr e) = subst (c ≺_) e cb

      Fa-correct : Correct Fa R
      Fa-correct x v hxv = cmp , (λ w → fwd w , bwd w)
        where
        Read : Type (ℓ-suc ℓ)
        Read = Σ[ b ∶ Dom ] (Below b × (↪ b ≡ x .fst) × (col b ≡ v .fst))

        found : ∥ Read ∥♯[ ℓ ]
        found = Fa-pair x v hxv

        build : Read → Complete Fa R x × ValueIs Fa R x v
        build (b , (k , ex , ev)) = cmpB , (λ w → fwdB w , bwdB w)
          where
          pred : (y : S) → Holds R y x → Σ[ c ∶ Dom ] ((c ≺ b) × (↪ c ≡ y .fst))
          pred y hy = c , (≺-in c b (subst2 (λ s t → pr s t ∈ᵗ R .fst)
                              (sym (toDom-val y my)) (sym ex) hy) , toDom-val y my)
            where
            my : Mem y
            my = Rsub y x hy .fst

            c : Dom
            c = toDom y my

          cmpB : Complete Fa R x
          cmpB y hy = ∣ colʟ c , subst (λ t → pr t (col c) ∈ᵗ Fa .fst) ec
                                 (Fa-in c (inl (below-trans cb k))) ∣♯
            where
            c = pred y hy .fst
            cb = pred y hy .snd .fst
            ec = pred y hy .snd .snd

          fwdB : (w : S) → w .fst ∈ᵗ v .fst → Src Fa R x w
          fwdB w w∈ = map♯ read (col-out b (w .fst) (subst (w .fst ∈ᵗ_) (sym ev) w∈))
            where
            read : Σ[ r ∶ Dom ] ((r ≺ b) × (col r ≡ w .fst)) → Σ[ y ∶ S ] (Holds R y x × Holds Fa y w)
            read (r , (rb , er)) = up r
              , ( subst (λ t → pr (↪ r) t ∈ᵗ R .fst) ex (≺-out r b rb)
                , subst (λ t → pr (↪ r) t ∈ᵗ Fa .fst) er (Fa-in r (inl (below-trans rb k))) )

          bwdB : (w : S) → Src Fa R x w → w .fst ∈ᵗ v .fst
          bwdB w = rec♯ ((w .fst ∈ v .fst) .fst) ((w .fst ∈ v .fst) .snd) (λ { (y , (hy , fy)) →
            rec♯ ((w .fst ∈ v .fst) .fst) ((w .fst ∈ v .fst) .snd) (read y hy) (Fa-pair y w fy) })
            where
            read : (y : S) → Holds R y x
                 → Σ[ c ∶ Dom ] (Below c × (↪ c ≡ y .fst) × (col c ≡ w .fst))
                 → w .fst ∈ᵗ v .fst
            read y hy (c , (_ , ey , ew)) =
              subst2 _∈ᵗ_ ew ev (col-in b c cb)
              where
              cb : c ≺ b
              cb = ≺-in c b (subst2 (λ s t → pr s t ∈ᵗ R .fst) (sym ey) (sym ex) hy)

        cmp : Complete Fa R x
        cmp y hy = rec♯ ∥ Σ[ u ∶ S ] Holds Fa y u ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
          (λ t → build t .fst y hy) found

        fwd : (w : S) → w .fst ∈ᵗ v .fst → Src Fa R x w
        fwd w w∈ = rec♯ ∥ Σ[ y ∶ S ] (Holds R y x × Holds Fa y w) ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
          (λ t → build t .snd w .fst w∈) found

        bwd : (w : S) → Src Fa R x w → w .fst ∈ᵗ v .fst
        bwd w s = rec♯ ((w .fst ∈ v .fst) .fst) ((w .fst ∈ v .fst) .snd)
          (λ t → build t .snd w .snd s) found

      approx-step : ⟨ (colʟ a ∷ up a ∷ []) ⊨ CF.colFo ⟩♯
      approx-step = CF.colFo-in (colʟ a) (up a) Fa Fa-correct (Fa-in a (inr refl))

    approx : (a : Dom) → ⟨ (colʟ a ∷ up a ∷ []) ⊨ CF.colFo ⟩♯
    approx = W.induction wf (λ a → ((colʟ a ∷ up a ∷ []) ⊨ CF.colFo) .fst)
      (λ a → ((colʟ a ∷ up a ∷ []) ⊨ CF.colFo) .snd)
      (λ a IH → Approx.approx-step a IH)

    approx-at : (q : S) (mq : Mem q) → ⟨ (colʟ (toDom q mq) ∷ q ∷ []) ⊨ CF.colFo ⟩♯
    approx-at q mq = colFo-at (colʟ (toDom q mq)) (up-toDom q mq) (approx (toDom q mq))

    private
      otR : Recursion
      otR = record
        { dom   = D
        ; graph = CF.colFo
        ; funct = λ q mq → (colʟ (toDom q mq) , approx-at q mq)
            , λ { (v , hv) → Σ≡Prop (λ w → ((w ∷ q ∷ []) ⊨ CF.colFo) .fst .snd)
                (sym (Σ≡Prop (λ w → (isL w) .snd) (colFo-val q mq v hv))) } }

      module OT = Of otR using ( table; table-in; table-out )

    otL : S
    otL = OT.table

    otL-in : (b : Dom) → col b ∈ᵗ otL .fst
    otL-in b = OT.table-in (up b) (colʟ b) (up-mem b) (approx b)

    otL-out : (y : V♯) → y ∈ᵗ otL .fst → ∥ Σ[ b ∶ Dom ] (col b ≡ y) ∥♯[ ℓ ]
    otL-out y hy = map♯ (λ { (q , (mq , h)) → toDom q mq , sym (colFo-val q mq yS h) })
      (OT.table-out yS hy)
      where
      yS : S
      yS = y , isL-trans {x = otL .fst} {y = y} hy (otL .snd)

    module CT = RecursionGraph otR using ( F; F-in; F-out; pair-out; sv; dm )

    colTable : S
    colTable = CT.F

    colTable-in : (b : Dom) → pr (↪ b) (col b) ∈ᵗ colTable .fst
    colTable-in b = subst (λ t → pr (↪ b) t ∈ᵗ colTable .fst)
      (cong col (Dom≡ (toDom-val (up b) (up-mem b)))) (CT.F-in (up b) (up-mem b))

    colTable-out : (y : S) → ⟨ y ∈ˢ colTable ⟩♯
                 → ∥ Σ[ b ∶ Dom ] (y .fst ≡ pr (↪ b) (col b)) ∥♯[ ℓ ]
    colTable-out y hy = map♯ (λ { (q , mq , e) → toDom q mq
      , e ∙ cong (λ t → pr t (col (toDom q mq))) (sym (toDom-val q mq)) }) (CT.F-out (y .fst) hy)

    Fib : S → S → Type (ℓ-suc ℓ)
    Fib x v = Σ[ mx ∶ Mem x ] (v .fst ≡ col (toDom x mx))

    isPropFib : (x v : S) → isProp (Fib x v)
    isPropFib x v = isPropΣ (isPropMem x) (λ mx → trunc (v .fst) (col (toDom x mx)))

    colTable-pair : (x v : S) → Holds colTable x v → Fib x v
    colTable-pair = CT.pair-out
```

</div>
</details>

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Code (D R : S)
            (Rsub : (y x : S) → Holds R y x
                  → (y .fst ∈ᵗ D .fst) × (x .fst ∈ᵗ D .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Internal D R Rsub public
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Conjuncts (wf : W.WellFounded♯)
                   (≺-trans : {a b c : Dom} → a ≺ b → b ≺ c → a ≺ c) where
```
</summary>
<div class="submodule-fold-content">

```agda
    open Graph wf ≺-trans public

    γ : Vec S 2
    γ = colTable ∷ D ∷ []

    sv : ⟨ γ ⊨ svAt zero ⟩♯
    sv = CT.sv

    dm : ⟨ γ ⊨ domAt zero (suc zero) ⟩♯
    dm = CT.dm

    ran : (x y : S) → Holds colTable x y → y .fst ∈ᵗ otL .fst
    ran x y h = subst (_∈ᵗ otL .fst) (sym ((colTable-pair x y h) .snd))
      (otL-in (toDom x ((colTable-pair x y h) .fst)))

    module Inj (tri : (a b : Dom) → ∥ (a ≺ b) ⊎ ((a ≡ b) ⊎ (b ≺ a)) ∥♯[ ℓ ]) where
      col-inj : (a b : Dom) → col a ≡ col b → a ≡ b
      col-inj a b e = Dom≡ (rec♯ ((↪ a ≡ ↪ b) , trunc _ _) (nullPath (↪ a) (↪ b)) go (tri a b))
        where
        go : (a ≺ b) ⊎ ((a ≡ b) ⊎ (b ≺ a)) → ↪ a ≡ ↪ b
        go (inl k)       = ⊥₀-rec (∈-irrefl (col b)
          (subst (_∈ᵗ col b) e (col-in b a k)))
        go (inr (inl q)) = cong ↪ q
        go (inr (inr k)) = ⊥₀-rec (∈-irrefl (col a)
          (subst (_∈ᵗ col a) (sym e) (col-in a b k)))

      ij : ⟨ γ ⊨ injAt zero ⟩♯
      ij = injAt-in zero γ (λ y x x' p q →
        let (m , e)   = colTable-pair x y p
            (m' , e') = colTable-pair x' y q
        in sym (toDom-val x m)
         ∙ cong ↪ (col-inj (toDom x m) (toDom x' m') (sym e ∙ e'))
         ∙ toDom-val x' m')

      code : InjCode colTable D otL
      code = sv , dm , ij , ran

      module Inverse (X Y : S)
        (pre : (x : S) → x .fst ∈ᵗ X .fst → Σ[ b ∶ Dom ] (col b ≡ x .fst))
        (bound : (x : S) (mx : x .fst ∈ᵗ X .fst) → ↪ (pre x mx .fst) ∈ᵗ Y .fst) where
        SourceMem : S → Type (ℓ-suc ℓ)
        SourceMem x = x .fst ∈ᵗ X .fst

        fn : (x : S) → SourceMem x → S
        fn x mx = up (pre x mx .fst)

        opaque
          graph : Formula S 2
          graph = appC colTable zero (suc zero)

          at : (y x : S) → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ ≡ Holds colTable y x
          at y x = cong ⟨_⟩♯ (appC-adequate colTable zero (suc zero) (y ∷ x ∷ []))

        only : (x : S) (mx : SourceMem x) (y : S) → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → y ≡ fn x mx
        only x mx y hy = sym (up-toDom y my)
          ∙ cong up (col-inj (toDom y my) (pre x mx .fst) (sym (f .snd) ∙ sym (pre x mx .snd)))
          where
          f = colTable-pair y x (transport (at y x) hy)
          my = f .fst

        M : DefinableMap
        M = record
          { dom = X ; cod = Y ; fn = fn ; into = bound ; graph = graph
          ; defines = λ x mx → transport (sym (at (fn x mx) x))
              (subst (λ w → pr (↪ (pre x mx .fst)) w ∈ᵗ colTable .fst)
                (pre x mx .snd)
                (colTable-in (pre x mx .fst)))
          ; only = only }

        inj : (x : S) (mx : SourceMem x) (x' : S) (mx' : SourceMem x')
            → (fn x mx) .fst ≡ (fn x' mx') .fst → x .fst ≡ x' .fst
        inj x mx x' mx' e = sym (pre x mx .snd) ∙ cong col (Dom≡ e) ∙ pre x' mx' .snd

        injL : InjL X Y
        injL = DefinableInj.injL M inj
```

</div>
</details>

</div>
</details>

