```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# An internal table of stage orders
<!--zh-->
# 层序的内部表
<!--ja-->
# 段階順序の内部の表
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter represents the well-order of each constructible stage by a set of the constructible universe (`relL`{.Agda}), so that formulas interpreted there can quantify over the comparison. The result is conditional on a formula that correctly describes one recursive step of the stage orders, which is a parameter of the module `Described`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章用可构造宇宙中的集合表示每个可构造层的良序 (`relL`{.Agda})，使在其中解释的公式能够量化这条比较关系。结论以一条正确描述层序单步递归的公式为条件，该公式是模块 `Described`{.Agda} 的参数。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、各構成可能段階の整列順序を構成可能宇宙の集合で表し (`relL`{.Agda})、そこで解釈される論理式がこの比較に対して量化できるようにする。結果は、段階順序の再帰の一段階を正しく記述する論理式を前提とし、この論理式はモジュール `Described`{.Agda} の引数である。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.OrderTable {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯; ⟨_⟩♯; hProp♯≡; sepSheaf; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯; map♯
        ; module Connectives; recΩ )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; ∈-induction; Path♯; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; isSheafL; Lset; Lset→isL; IsOrd; isPropIsOrd )
open import L.Ordinal {ℓ} Ωr using ( mem-ord )
open import L.Axioms.Basic {ℓ} Ωr using ( extensionalL )
open import L.Axioms.Full {ℓ} Ωr using ( hasReplacementL; hasSeparationL )
open import L.Recursion {ℓ} Ωr using ( mereFunct; smallDom )
open import L.Coding.Model {ℓ} Ωr using ( domAt-intro; prʟ; prʟ-fst )
open import L.Coding.Expressions {ℓ} Ωr using ( extAt; extAt-in; extAt-out; extAt-in-both )
open import L.Coding.HierarchySequence {ℓ} Ωr using ( module RecShape )
open import L.Choice.StageOrders {ℓ} Ωr using ( Mem; relOf; orderData; orderAt; carry )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
```

```agda
open ZFStructure 𝒮ʟ using ( S; isSetS; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open Classical (ΩResizing→Resizing Ωr) using ( extract )
```

```agda
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  sh2 : ∀ {n} → Fin n → Fin (suc (suc n))
  sh2 i = suc (suc i)

  PathΩ : V♯ → V♯ → Ω♯ ℓ
  PathΩ a p = Path♯ a p , nullPath a p

  nullEqS : (a b : S) → isNull ℓ ((a ≡ b) , isSetS a b)
  nullEqS a b P d f = sepSheaf isSheafL P d a b f
```

```agda
Ordering : (α : V♯) → IsOrd α → Mem (Lset α) → Mem (Lset α) → Ω♯ ℓ
Ordering α oα a b = orderData α oα .fst a b

strict : (α : V♯) (oα : IsOrd α) (a b : Mem (Lset α))
       → ⟨ Ordering α oα a b ⟩♯ → relOf (orderAt α oα) a b
strict α oα a b h = h
```

```agda
Related : V♯ → V♯ → Ω♯ ℓ
Related α z = ∃̃[ oα ∶ IsOrd α ] (∃̃[ a ∶ Mem (Lset α) ] (∃̃[ b ∶ Mem (Lset α) ]
  (PathΩ z (pr (a .fst) (b .fst)) ∧̃ Ordering α oα a b)))

Realizes : V♯ → S → Ω♯ ℓ
Realizes α r = ∀̃[ z ∶ S ] (((z .fst ∈ r .fst) ⇒̃ Related α (z .fst))
                          ∧̃ (Related α (z .fst) ⇒̃ (z .fst ∈ r .fst)))

IsRel : V♯ → S → Type (ℓ-suc ℓ)
IsRel α r = ⟨ Realizes α r ⟩♯

rel-path : (α : V♯) (r : S) → IsRel α r
         → (z : S) → (z .fst ∈ r .fst) ≡ Related α (z .fst)
rel-path α r p z = hProp♯≡ (p z .fst) (p z .snd)

rel-unique : (α : V♯) (r r' : S) → IsRel α r → IsRel α r' → r ≡ r'
rel-unique α r r' p q = extensionalL
  (λ z → rel-path α r p z ∙ sym (rel-path α r' q z))

related-elim : (α z : V♯) (G : Ω♯ ℓ)
             → ((o : IsOrd α) (a b : Mem (Lset α))
                → z ≡ pr (a .fst) (b .fst) → ⟨ Ordering α o a b ⟩♯ → ⟨ G ⟩♯)
             → ⟨ Related α z ⟩♯ → ⟨ G ⟩♯
related-elim α z G k = recΩ G λ s →
  recΩ G (λ t → recΩ G (λ u → k (s .fst) (t .fst) (u .fst) (u .snd .fst) (u .snd .snd)) (t .snd))
    (s .snd)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (α : V♯) (oα : IsOrd α) (a b : Mem (Lset α)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  related-in : relOf (orderAt α oα) a b → ⟨ Related α (pr (a .fst) (b .fst)) ⟩♯
  related-in h = ∣ oα , ∣ a , ∣ b , (refl , h) ∣♯ ∣♯ ∣♯

  related-out : ⟨ Related α (pr (a .fst) (b .fst)) ⟩♯ → relOf (orderAt α oα) a b
  related-out = related-elim α (pr (a .fst) (b .fst)) (Ordering α oα a b) atOrd
    where
    atOrd : (o : IsOrd α) (a' b' : Mem (Lset α))
          → pr (a .fst) (b .fst) ≡ pr (a' .fst) (b' .fst)
          → ⟨ Ordering α o a' b' ⟩♯ → ⟨ Ordering α oα a b ⟩♯
    atOrd o a' b' q k = subst2 (relOf (orderAt α oα)) (sym ea) (sym eb)
      (subst (λ o' → relOf (orderAt α o') a' b') (isPropIsOrd α o oα) k)
      where
      ea : a ≡ a'
      ea = Σ≡Prop (λ x → (x ∈ Lset α) .fst .snd) (pr-inj q .fst)
      eb : b ≡ b'
      eb = Σ≡Prop (λ x → (x ∈ Lset α) .fst .snd) (pr-inj q .snd)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (α : V♯) (oα : IsOrd α) (r : S) (hr : IsRel α r) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    memL : Mem (Lset α) → S
    memL c = c .fst , Lset→isL α oα (c .fst) (c .snd)

    toPlain : (a b : Mem (Lset α)) → (prʟ (memL a) (memL b)) .fst ∈ᵗ r .fst
            → pr (a .fst) (b .fst) ∈ᵗ r .fst
    toPlain a b = subst (λ x → x ∈ᵗ r .fst) (prʟ-fst (memL a) (memL b))

    fromPlain : (a b : Mem (Lset α)) → pr (a .fst) (b .fst) ∈ᵗ r .fst
              → (prʟ (memL a) (memL b)) .fst ∈ᵗ r .fst
    fromPlain a b = subst (λ x → x ∈ᵗ r .fst) (sym (prʟ-fst (memL a) (memL b)))

    relToPlain : (a b : Mem (Lset α)) → ⟨ Related α ((prʟ (memL a) (memL b)) .fst) ⟩♯
               → ⟨ Related α (pr (a .fst) (b .fst)) ⟩♯
    relToPlain a b = subst (λ x → ⟨ Related α x ⟩♯) (prʟ-fst (memL a) (memL b))

    relFromPlain : (a b : Mem (Lset α)) → ⟨ Related α (pr (a .fst) (b .fst)) ⟩♯
                 → ⟨ Related α ((prʟ (memL a) (memL b)) .fst) ⟩♯
    relFromPlain a b = subst (λ x → ⟨ Related α x ⟩♯) (sym (prʟ-fst (memL a) (memL b)))

  rel-fill : (a b : Mem (Lset α)) → relOf (orderAt α oα) a b
           → pr (a .fst) (b .fst) ∈ᵗ r .fst
  rel-fill a b h = toPlain a b
    (hr (prʟ (memL a) (memL b)) .snd (relFromPlain a b (related-in α oα a b h)))

  rel-rep : (a b : Mem (Lset α))
          → pr (a .fst) (b .fst) ∈ᵗ r .fst → relOf (orderAt α oα) a b
  rel-rep a b h = related-out α oα a b
    (relToPlain a b (hr (prʟ (memL a) (memL b)) .fst (fromPlain a b h)))

  private
    atIx : ⟪ Lset α ⟫ → Mem (Lset α)
    atIx m = ⟪ Lset α ⟫↪ m , member (Lset α) m

  open SWO♯ (carry (Lset α) (orderAt α oα)) using () renaming ( _<∙_ to _≺ᶜ_ )

  ixRel-fill : (u v : ⟪ Lset α ⟫) → u ≺ᶜ v
             → pr (⟪ Lset α ⟫↪ u) (⟪ Lset α ⟫↪ v) ∈ᵗ r .fst
  ixRel-fill u v = rel-fill (atIx u) (atIx v)

  ixRel-rep : (u v : ⟪ Lset α ⟫)
            → pr (⟪ Lset α ⟫↪ u) (⟪ Lset α ⟫↪ v) ∈ᵗ r .fst → u ≺ᶜ v
  ixRel-rep u v = rel-rep (atIx u) (atIx v)
```

</div>
</details>

```agda
Values : S → V♯ → Type (ℓ-suc ℓ)
Values h B = (c r : S) → c .fst ∈ᵗ B
           → pr (c .fst) (r .fst) ∈ᵗ h .fst → IsRel (c .fst) r

Entries : S → V♯ → Type (ℓ-suc ℓ)
Entries h B = (c : S) → c .fst ∈ᵗ B
            → ∥ (Σ[ r ∶ S ] pr (c .fst) (r .fst) ∈ᵗ h .fst) ∥♯[ ℓ ]

Domain : S → V♯ → Type (ℓ-suc ℓ)
Domain h B = (c r : S) → pr (c .fst) (r .fst) ∈ᵗ h .fst → c .fst ∈ᵗ B
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Described
  (Cond : ∀ {n} → Fin n → Fin n → Formula S (suc n))
  (Cond₀ : S → S → Formula S 1)
  (cond-spec : ∀ {n} (b f : Fin n) (γ : Vec S n) → IsOrd ((lookup b γ) .fst)
             → Values (lookup f γ) ((lookup b γ) .fst)
             → Entries (lookup f γ) ((lookup b γ) .fst)
             → (z : S)
             → ((z ∷ γ) ⊨ Cond b f) ≡ Related ((lookup b γ) .fst) (z .fst))
  (cond₀-spec : (b f : S) → IsOrd (b .fst)
              → Values f (b .fst) → Entries f (b .fst)
              → (z : S) → ((z ∷ []) ⊨ Cond₀ b f) ≡ Related (b .fst) (z .fst))
  where
```
</summary>
<div class="submodule-fold-content">

```agda
  StepAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  StepAt v b f = extAt v (Cond b f)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (v b f : Fin n) (γ : Vec S n)
           (ob : IsOrd ((lookup b γ) .fst))
           (vals : Values (lookup f γ) ((lookup b γ) .fst))
           (ents : Entries (lookup f γ) ((lookup b γ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      same : (z : S) → ((z ∷ γ) ⊨ Cond b f) ≡ Related ((lookup b γ) .fst) (z .fst)
      same = cond-spec b f γ ob vals ents

    step-rel : ⟨ γ ⊨ StepAt v b f ⟩♯ → IsRel ((lookup b γ) .fst) (lookup v γ)
    step-rel h z =
        (λ hz → subst ⟨_⟩♯ (same z) (extAt-out v (Cond b f) γ h z hz))
      , (λ hz → extAt-in v (Cond b f) γ h z (subst ⟨_⟩♯ (sym (same z)) hz))

    step-table : IsRel ((lookup b γ) .fst) (lookup v γ) → ⟨ γ ⊨ StepAt v b f ⟩♯
    step-table sp = extAt-in-both v (Cond b f) γ
      (λ z hz → subst ⟨_⟩♯ (sym (same z)) (sp z .fst hz))
      (λ z h → sp z .snd (subst ⟨_⟩♯ (same z) h))
```

</div>
</details>

```agda
  module A = RecShape StepAt
  open A using ( ApproxAt; GraphAt; ApproxAt-dom; ApproxAt-value; ApproxAt-step
               ; ApproxAt-in; GraphOf; Graph-in; Graph-out
               ; PairGraphAt; PairOf; PairGraph-in; PairGraph-out )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (f a : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      Value : V♯ → hProp (ℓ-suc ℓ)
      Value u = (⟨ isL u ⟩ → IsOrd u → (r : S)
                → pr u (r .fst) ∈ᵗ (lookup f γ) .fst → IsRel u r)
              , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ r → isPropΠ λ _ → (Realizes u r) .fst .snd

      nValue : (u : V♯) → isNull ℓ (Value u)
      nValue u P d g hu ou r p = (Realizes u r) .snd P d λ q → g q hu ou r p

    approx-val : ⟨ γ ⊨ ApproxAt f a ⟩♯ → IsOrd ((lookup a γ) .fst)
               → (c : S) → IsOrd (c .fst) → (r : S)
               → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst → IsRel (c .fst) r
    approx-val h oa c = ∈-induction Value nValue go (c .fst) (c .snd)
      where
      go : (u : V♯) → ((t : V♯) → t ∈ᵗ u → ⟨ Value t ⟩) → ⟨ Value u ⟩
      go u IH hu ou r p = step-rel zero (suc zero) (sh2 f) (r ∷ d ∷ γ) ou vals ents
        (ApproxAt-step f a γ h d r p)
        where
        d : S
        d = u , hu
        u∈a : u ∈ᵗ (lookup a γ) .fst
        u∈a = ApproxAt-dom f a γ h d r p
        vals : Values (lookup f γ) u
        vals e t e∈ q =
          IH (e .fst) e∈ (e .snd) (mem-ord {A = u} ou (e .fst) e∈) t q
        ents : Entries (lookup f γ) u
        ents e e∈ = ApproxAt-value f a γ h e (oa .fst {x = u} {y = e .fst} e∈ u∈a)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (w b : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
    graph-only : ⟨ γ ⊨ GraphAt w b ⟩♯ → IsOrd ((lookup b γ) .fst)
               → IsRel ((lookup b γ) .fst) (lookup w γ)
    graph-only h ob = recΩ (Realizes ((lookup b γ) .fst) (lookup w γ))
      read (Graph-out w b γ h)
      where
      read : GraphOf w b γ → IsRel ((lookup b γ) .fst) (lookup w γ)
      read (f , (ha , hs)) = step-rel (suc w) (suc b) zero (f ∷ γ) ob vals ents hs
        where
        vals : Values f ((lookup b γ) .fst)
        vals c r c∈ p = approx-val zero (suc b) (f ∷ γ) ha ob c
          (mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈) r p
        ents : Entries f ((lookup b γ) .fst)
        ents = ApproxAt-value zero (suc b) (f ∷ γ) ha

    graph-table : (h : S) → IsOrd ((lookup b γ) .fst)
                → Values h ((lookup b γ) .fst) → Entries h ((lookup b γ) .fst)
                → Domain h ((lookup b γ) .fst)
                → IsRel ((lookup b γ) .fst) (lookup w γ) → ⟨ γ ⊨ GraphAt w b ⟩♯
    graph-table h ob vals ents dom sp = Graph-in w b γ h approx
      (step-table (suc w) (suc b) zero (h ∷ γ) ob vals ents sp)
      where
      onDom : (c : S)
            → (∥ (Σ[ r ∶ S ] pr (c .fst) (r .fst) ∈ᵗ h .fst) ∥♯[ ℓ ]
               → c .fst ∈ᵗ (lookup b γ) .fst)
            × (c .fst ∈ᵗ (lookup b γ) .fst
               → ∥ (Σ[ r ∶ S ] pr (c .fst) (r .fst) ∈ᵗ h .fst) ∥♯[ ℓ ])
      onDom c = (λ hr → recΩ (c .fst ∈ (lookup b γ) .fst)
                          (λ t → dom c (t .fst) (t .snd)) hr)
              , ents c

      onStep : (c r : S) → pr (c .fst) (r .fst) ∈ᵗ h .fst
             → ⟨ (r ∷ c ∷ h ∷ γ) ⊨ StepAt zero (suc zero) (suc (suc zero)) ⟩♯
      onStep c r p = step-table zero (suc zero) (suc (suc zero)) (r ∷ c ∷ h ∷ γ)
        oc vals' ents' (vals c r c∈ p)
        where
        c∈ : c .fst ∈ᵗ (lookup b γ) .fst
        c∈ = dom c r p
        oc : IsOrd (c .fst)
        oc = mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈
        vals' : Values h (c .fst)
        vals' e t _ q = vals e t (dom e t q) q
        ents' : Entries h (c .fst)
        ents' e e∈ = ents e (ob .fst {x = c .fst} {y = e .fst} e∈ c∈)

      approx : ⟨ (h ∷ γ) ⊨ ApproxAt zero (suc b) ⟩♯
      approx = ApproxAt-in zero (suc b) (h ∷ γ)
        (domAt-intro zero (suc b) (h ∷ γ) onDom) onStep
```

</div>
</details>

```agda
  Recorded : V♯ → V♯ → Ω♯ ℓ
  Recorded B z = ∃̃[ c ∶ S ] ((c .fst ∈ B)
    ∧̃ (∃̃[ r ∶ S ] (PathΩ z (pr (c .fst) (r .fst)) ∧̃ Realizes (c .fst) r)))

  TableSpec : V♯ → S → Ω♯ ℓ
  TableSpec B h = ∀̃[ z ∶ S ] (((z .fst ∈ h .fst) ⇒̃ Recorded B (z .fst))
                            ∧̃ (Recorded B (z .fst) ⇒̃ (z .fst ∈ h .fst)))

  IsTable : V♯ → S → Type (ℓ-suc ℓ)
  IsTable B h = ⟨ TableSpec B h ⟩♯

  Bundle : V♯ → Type (ℓ-suc ℓ)
  Bundle α = Σ[ h ∶ S ] Σ[ r ∶ S ] (IsTable α h × IsRel α r)

  recorded-elim : (B z : V♯) (G : Ω♯ ℓ)
                → ((c r : S) → c .fst ∈ᵗ B → z ≡ pr (c .fst) (r .fst)
                   → IsRel (c .fst) r → ⟨ G ⟩♯)
                → ⟨ Recorded B z ⟩♯ → ⟨ G ⟩♯
  recorded-elim B z G k = recΩ G λ s →
    recΩ G (λ t → k (s .fst) (t .fst) (s .snd .fst) (t .snd .fst) (t .snd .snd))
      (s .snd .snd)

  table-unique : (B : V♯) (h h' : S) → IsTable B h → IsTable B h' → h ≡ h'
  table-unique B h h' p q = extensionalL λ z →
    hProp♯≡ (λ m → q z .snd (p z .fst m)) (λ m → p z .snd (q z .fst m))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (B : V♯) (oB : IsOrd B) (h : S) (sp : IsTable B h) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      toRecorded : (c r : S) → pr (c .fst) (r .fst) ∈ᵗ h .fst
                 → ⟨ Recorded B (pr (c .fst) (r .fst)) ⟩♯
      toRecorded c r p = subst (λ x → ⟨ Recorded B x ⟩♯) (prʟ-fst c r)
        (sp (prʟ c r) .fst (subst (λ x → x ∈ᵗ h .fst) (sym (prʟ-fst c r)) p))

      fromRecorded : (c r : S) → ⟨ Recorded B (pr (c .fst) (r .fst)) ⟩♯
                   → pr (c .fst) (r .fst) ∈ᵗ h .fst
      fromRecorded c r q = subst (λ x → x ∈ᵗ h .fst) (prʟ-fst c r)
        (sp (prʟ c r) .snd (subst (λ x → ⟨ Recorded B x ⟩♯) (sym (prʟ-fst c r)) q))

      inner : (c r d t : S) → d .fst ∈ᵗ B
            → pr (c .fst) (r .fst) ≡ pr (d .fst) (t .fst) → IsRel (d .fst) t
            → ⟨ (c .fst ∈ B) ∧̃ Realizes (c .fst) r ⟩♯
      inner c r d t d∈ q hr =
          subst (λ x → x ∈ᵗ B) (sym (pr-inj q .fst)) d∈
        , subst2 IsRel (sym (pr-inj q .fst)) (sym rt) hr
        where
        rt : r ≡ t
        rt = Σ≡Prop (λ x → (isL x) .snd) (pr-inj q .snd)

      read : (c r : S) → pr (c .fst) (r .fst) ∈ᵗ h .fst
           → ⟨ (c .fst ∈ B) ∧̃ Realizes (c .fst) r ⟩♯
      read c r p = recorded-elim B (pr (c .fst) (r .fst))
        ((c .fst ∈ B) ∧̃ Realizes (c .fst) r) (inner c r) (toRecorded c r p)

    table-out : Domain h B × Values h B
    table-out = (λ c r p → read c r p .fst) , (λ c r _ p → read c r p .snd)

    table-in : (c r : S) → c .fst ∈ᵗ B → IsRel (c .fst) r
             → pr (c .fst) (r .fst) ∈ᵗ h .fst
    table-in c r c∈ hr = fromRecorded c r ∣ c , (c∈ , ∣ r , (refl , hr) ∣♯) ∣♯
```

</div>
</details>

```agda
  bound : (α : V♯) (oα : IsOrd α)
        → Σ[ D ∶ S ] ((z : S) → ⟨ Related α (z .fst) ⟩♯ → z .fst ∈ᵗ D .fst)
  bound α oα = d .fst , confine
    where
    ixL : ⟪ Lset α ⟫ → S
    ixL m = ⟪ Lset α ⟫↪ m , Lset→isL α oα (⟪ Lset α ⟫↪ m) (member (Lset α) m)

    d : Σ[ D ∶ S ] ((p : ⟪ Lset α ⟫ × ⟪ Lset α ⟫)
                    → ⟨ prʟ (ixL (p .fst)) (ixL (p .snd)) ∈ˢ D ⟩♯)
    d = smallDom (⟪ Lset α ⟫ × ⟪ Lset α ⟫) (λ p → prʟ (ixL (p .fst)) (ixL (p .snd)))

    onPair : (a b : Mem (Lset α)) → pr (a .fst) (b .fst) ∈ᵗ (d .fst) .fst
    onPair a b = subst (λ x → x ∈ᵗ (d .fst) .fst)
      (prʟ-fst (ixL (fa .fst)) (ixL (fb .fst))
        ∙ cong₂ pr (fa .snd) (fb .snd))
      (d .snd (fa .fst , fb .fst))
      where
      fa : Σ[ m ∶ ⟪ Lset α ⟫ ] (⟪ Lset α ⟫↪ m ≡ a .fst)
      fa = ∈-asFiber {z = a .fst} {v = Lset α} (a .snd)
      fb : Σ[ m ∶ ⟪ Lset α ⟫ ] (⟪ Lset α ⟫↪ m ≡ b .fst)
      fb = ∈-asFiber {z = b .fst} {v = Lset α} (b .snd)

    confine : (z : S) → ⟨ Related α (z .fst) ⟩♯ → z .fst ∈ᵗ (d .fst) .fst
    confine z = related-elim α (z .fst) (z .fst ∈ (d .fst) .fst) at
      where
      at : (o : IsOrd α) (a b : Mem (Lset α))
         → z .fst ≡ pr (a .fst) (b .fst) → ⟨ Ordering α o a b ⟩♯
         → z .fst ∈ᵗ (d .fst) .fst
      at o a b q _ = subst (λ x → x ∈ᵗ (d .fst) .fst) (sym q) (onPair a b)

  opaque
    extractBundle : (B : V♯) → ∥ Bundle B ∥♯[ ℓ ] → Bundle B
    extractBundle B t = hT .fst , (hR .fst , (hT .snd , hR .snd))
      where
      hT : Σ[ h ∶ S ] IsTable B h
      hT = extract isSheafL (λ h → TableSpec B h .fst) (λ h → TableSpec B h .snd)
             (table-unique B) (map♯ (λ b → b .fst , b .snd .snd .fst) t)
      hR : Σ[ r ∶ S ] IsRel B r
      hR = extract isSheafL (λ r → Realizes B r .fst) (λ r → Realizes B r .snd)
             (rel-unique B) (map♯ (λ b → b .snd .fst , b .snd .snd .snd) t)

  opaque
    tableBuild : (φ : Formula S 2) → φ ≡ PairGraphAt zero (suc zero)
               → (α : V♯)
               → ((δ : V♯) → δ ∈ᵗ α → ⟨ isL δ ⟩ → IsOrd δ → ∥ Bundle δ ∥♯[ ℓ ])
               → ⟨ isL α ⟩ → IsOrd α → ∥ Bundle α ∥♯[ ℓ ]
    tableBuild φ qφ α IH hα oα = ∣ rep .fst .fst , (sep .fst .fst , (spec , rspec)) ∣♯
      where
      A : S
      A = α , hα

      ordOf : (c : S) → c .fst ∈ᵗ α → IsOrd (c .fst)
      ordOf c c∈ = mem-ord {A = α} oα (c .fst) c∈

      bun : (c : S) → c .fst ∈ᵗ α → Bundle (c .fst)
      bun c c∈ = extractBundle (c .fst) (IH (c .fst) c∈ (c .snd) (ordOf c c∈))

      value : (c : S) → c .fst ∈ᵗ α → S
      value c c∈ = bun c c∈ .snd .fst

      relOK : (c : S) (c∈ : c .fst ∈ᵗ α) → IsRel (c .fst) (value c c∈)
      relOK c c∈ = bun c c∈ .snd .snd .snd

      entry : (c : S) → c .fst ∈ᵗ α → S
      entry c c∈ = prʟ c (value c c∈)

      below : (c : S) (c∈ : c .fst ∈ᵗ α) (k : S)
            → ⟨ (value c c∈ ∷ k ∷ c ∷ []) ⊨ GraphAt zero (suc (suc zero)) ⟩♯
      below c c∈ k = graph-table zero (suc (suc zero))
        (value c c∈ ∷ k ∷ c ∷ []) (bun c c∈ .fst) (ordOf c c∈)
        (reads .snd) ents (reads .fst) (relOK c c∈)
        where
        reads : Domain (bun c c∈ .fst) (c .fst) × Values (bun c c∈ .fst) (c .fst)
        reads = table-out (c .fst) (ordOf c c∈) (bun c c∈ .fst)
                  (bun c c∈ .snd .snd .fst)
        ents : Entries (bun c c∈ .fst) (c .fst)
        ents e e∈ = ∣ value e e∈' , table-in (c .fst) (ordOf c c∈) (bun c c∈ .fst)
                       (bun c c∈ .snd .snd .fst) e (value e e∈') e∈ (relOK e e∈') ∣♯
          where
          e∈' : e .fst ∈ᵗ α
          e∈' = oα .fst {x = c .fst} {y = e .fst} e∈ c∈

      holds : (c : S) (c∈ : c .fst ∈ᵗ α) → ⟨ (entry c c∈ ∷ c ∷ []) ⊨ φ ⟩♯
      holds c c∈ = PairGraph-in zero (suc zero) (entry c c∈ ∷ c ∷ []) φ qφ
        (value c c∈) (prʟ-fst c (value c c∈)) (below c c∈ (entry c c∈))

      only : (c : S) (c∈ : c .fst ∈ᵗ α) (k : S)
           → ⟨ (k ∷ c ∷ []) ⊨ φ ⟩♯ → k ≡ entry c c∈
      only c c∈ k h = rec♯ ((k ≡ entry c c∈) , isSetS k (entry c c∈)) (nullEqS k (entry c c∈))
        read (PairGraph-out zero (suc zero) (k ∷ c ∷ []) φ qφ h)
        where
        read : PairOf zero (suc zero) (k ∷ c ∷ []) φ qφ → k ≡ entry c c∈
        read (r , (q , hg)) = Σ≡Prop (λ x → (isL x) .snd)
          ( q
          ∙ cong (pr (c .fst)) (cong (λ p → p .fst) (rel-unique (c .fst) r (value c c∈)
              (graph-only zero (suc (suc zero)) (r ∷ k ∷ c ∷ []) hg (ordOf c c∈))
              (relOK c c∈)))
          ∙ sym (prʟ-fst c (value c c∈)) )

      fc : (c : S) → ⟨ c ∈ˢ A ⟩♯
         → isContr (Σ[ k ∶ S ] ⟨ (k ∷ c ∷ []) ⊨ φ ⟩♯)
      fc c c∈ = mereFunct φ c ∣ entry c c∈ , (holds c c∈ , only c c∈) ∣♯

      rep : isContr (SetOf (λ z → ∃̃[ c ∶ S ] (c ∈ˢ A) ∧̃ ((z ∷ c ∷ []) ⊨ φ)))
      rep = hasReplacementL A φ fc

      H : S
      H = rep .fst .fst

      toRec : (z : S) → z .fst ∈ᵗ H .fst → ⟨ Recorded α (z .fst) ⟩♯
      toRec z hz = recΩ (Recorded α (z .fst))
        (λ s → fromImage (s .fst) (s .snd .fst) (s .snd .snd))
        (subst ⟨_⟩♯ (rep .fst .snd z) hz)
        where
        fromImage : (c : S) (c∈ : c .fst ∈ᵗ α) → ⟨ (z ∷ c ∷ []) ⊨ φ ⟩♯
                  → ⟨ Recorded α (z .fst) ⟩♯
        fromImage c c∈ hp = ∣ c , (c∈ , ∣ value c c∈
          , ( cong (λ p → p .fst) (only c c∈ z hp) ∙ prʟ-fst c (value c c∈)
            , relOK c c∈ ) ∣♯) ∣♯

      fromRec : (z : S) → ⟨ Recorded α (z .fst) ⟩♯ → z .fst ∈ᵗ H .fst
      fromRec z = recorded-elim α (z .fst) (z .fst ∈ H .fst) toMem
        where
        toMem : (c r : S) → c .fst ∈ᵗ α → z .fst ≡ pr (c .fst) (r .fst)
              → IsRel (c .fst) r → z .fst ∈ᵗ H .fst
        toMem c r c∈ q hr = subst ⟨_⟩♯ (sym (rep .fst .snd z)) ∣ c , (c∈ , sat) ∣♯
          where
          zEntry : z ≡ entry c c∈
          zEntry = Σ≡Prop (λ x → (isL x) .snd)
            (q ∙ cong (pr (c .fst)) (cong (λ p → p .fst)
                   (rel-unique (c .fst) r (value c c∈) hr (relOK c c∈)))
               ∙ sym (prʟ-fst c (value c c∈)))
          sat : ⟨ (z ∷ c ∷ []) ⊨ φ ⟩♯
          sat = subst (λ t → ⟨ (t ∷ c ∷ []) ⊨ φ ⟩♯) (sym zEntry) (holds c c∈)

      spec : IsTable α H
      spec z = toRec z , fromRec z

      tvals : Values H α
      tvals = table-out α oα H spec .snd

      tents : Entries H α
      tents c c∈ = ∣ value c c∈
                  , table-in α oα H spec c (value c c∈) c∈ (relOK c c∈) ∣♯

      sep : isContr (SetOf (λ x → (x ∈ˢ bound α oα .fst)
                                ∧̃ ((x ∷ []) ⊨ Cond₀ A H)))
      sep = hasSeparationL (bound α oα .fst) (Cond₀ A H)

      rspec : IsRel α (sep .fst .fst)
      rspec z =
          (λ hz → subst ⟨_⟩♯ (cond₀-spec A H oα tvals tents z)
                    (subst ⟨_⟩♯ (sep .fst .snd z) hz .snd))
        , (λ hz → subst ⟨_⟩♯ (sym (sep .fst .snd z))
                    ( bound α oα .snd z hz
                    , subst ⟨_⟩♯ (sym (cond₀-spec A H oα tvals tents z)) hz ))

  private
    Mot : V♯ → hProp (ℓ-suc ℓ)
    Mot α = (⟨ isL α ⟩ → IsOrd α → ∥ Bundle α ∥♯[ ℓ ])
          , isPropΠ λ _ → isPropΠ λ _ → (∥ Bundle α ∥♯ₚ[ ℓ ]) .snd

    nMot : (α : V♯) → isNull ℓ (Mot α)
    nMot α P d g hα oα = isNull∥∥♯ _ P d λ p → g p hα oα

  opaque
    tableAt♯ : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → ∥ Bundle α ∥♯[ ℓ ]
    tableAt♯ = ∈-induction Mot nMot
      (λ α IH → tableBuild (PairGraphAt zero (suc zero)) refl α IH)

  opaque
    tableAt : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → Bundle α
    tableAt α hα oα = extractBundle α (tableAt♯ α hα oα)

  relL : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → S
  relL α hα oα = tableAt α hα oα .snd .fst

  relL-spec : (α : V♯) (hα : ⟨ isL α ⟩) (oα : IsOrd α) → IsRel α (relL α hα oα)
  relL-spec α hα oα = tableAt α hα oα .snd .snd .snd
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (α : V♯) (hα : ⟨ isL α ⟩) (oα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

```agda
    relL-fill : (a b : Mem (Lset α)) → relOf (orderAt α oα) a b
              → pr (a .fst) (b .fst) ∈ᵗ (relL α hα oα) .fst
    relL-fill = rel-fill α oα (relL α hα oα) (relL-spec α hα oα)

    relL-rep : (a b : Mem (Lset α))
             → pr (a .fst) (b .fst) ∈ᵗ (relL α hα oα) .fst
             → relOf (orderAt α oα) a b
    relL-rep = rel-rep α oα (relL α hα oα) (relL-spec α hα oα)
```

</div>
</details>

</div>
</details>

