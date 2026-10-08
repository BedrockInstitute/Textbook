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
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter represents the well-order of each constructible stage by a set of the constructible universe (`relL`{.Agda}), so that formulas interpreted there can quantify over the comparison. The result is conditional on a formula that correctly describes one recursive step of the stage orders, which is a parameter of the module `Described`{.Agda}. The table that collects these sets over the ordinals is built by the module `Table`{.Agda}, the same construction that collects the stages of the constructible hierarchy. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章用可构造宇宙中的集合表示每个可构造层的良序 (`relL`{.Agda})，使在其中解释的公式能够量化这条比较关系。结论以一条正确描述层序单步递归的公式为条件，该公式是模块 `Described`{.Agda} 的参数。把这些集合沿序数收集起来的表由模块 `Table`{.Agda} 构造，它与收集可构造层级各层的构造相同。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、各構成可能段階の整列順序を構成可能宇宙の集合で表し (`relL`{.Agda})、そこで解釈される論理式がこの比較に対して量化できるようにする。結果は、段階順序の再帰の一段階を正しく記述する論理式を前提とし、この論理式はモジュール `Described`{.Agda} の引数である。これらの集合を順序数にわたって集める表はモジュール `Table`{.Agda} によって構成され、これは構成可能階層の各段階を集める構成と同じである。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.OrderTable {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; hProp♯≡; ∣_∣♯; module Connectives; recΩ )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; PathΩ )
open import V.Presentation {ℓ} (Ω♯r→Ω₀r Ωr) using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Coding {ℓ} (Ω♯r→Ω₀r Ωr) using ( pr; pr-inj )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; Lset; Lset→isL; IsOrd; isPropIsOrd )
open import L.Axioms.Basic {ℓ} Ωr using ( extensionalL )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
open import L.Recursion {ℓ} Ωr using ( smallDom )
open import L.Coding.Model {ℓ} Ωr using ( prʟ; prʟ-fst )
open import L.Coding.Expressions {ℓ} Ωr using ( extAt; extAt-in; extAt-out; extAt-in-both )
open import L.Hierarchy {ℓ} Ωr using ( module Table )
open import L.Choice.StageOrders {ℓ} Ωr using ( Mem; relOf; orderData; orderAt; carry )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

```agda
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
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
private module RT = Table Realizes
open RT public using ( Values; Entries )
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

  relAt : (A H : S) → IsOrd (A .fst) → Values H (A .fst) → Entries H (A .fst)
        → Σ[ r ∶ S ] IsRel (A .fst) r
  relAt A H oA vals ents = sep .fst .fst , rspec
    where
    sep : isContr (SetOf (λ x → (x ∈ˢ bound (A .fst) oA .fst)
                              ∧̃ ((x ∷ []) ⊨ Cond₀ A H)))
    sep = hasSeparationL (bound (A .fst) oA .fst) (Cond₀ A H)

    rspec : IsRel (A .fst) (sep .fst .fst)
    rspec z =
        (λ hz → subst ⟨_⟩♯ (cond₀-spec A H oA vals ents z)
                  (subst ⟨_⟩♯ (sep .fst .snd z) hz .snd))
      , (λ hz → subst ⟨_⟩♯ (sym (sep .fst .snd z))
                  ( bound (A .fst) oA .snd z hz
                  , subst ⟨_⟩♯ (sym (cond₀-spec A H oA vals ents z)) hz ))

  private module RB = RT.Build StepAt step-rel step-table rel-unique relAt

  relL : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → S
  relL α hα oα = RB.tableAt α hα oα .snd .fst

  relL-spec : (α : V♯) (hα : ⟨ isL α ⟩) (oα : IsOrd α) → IsRel α (relL α hα oα)
  relL-spec α hα oα = RB.tableAt α hα oα .snd .snd .snd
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

