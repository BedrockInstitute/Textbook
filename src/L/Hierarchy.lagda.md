```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The constructible hierarchy inside L
<!--zh-->
# L 内部的可构造层级
<!--ja-->
# L の内部における構成可能階層
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter makes the constructible hierarchy visible from inside the constructible universe. A first-order graph describes tables that record the stages up to an ordinal; the chapter shows that the tower satisfies this graph, and collects the record into the constructible set `hierL`{.Agda}, whose members are the pairs of an index and the stage with that index (`hier-in`{.Agda}, `hier-out`{.Agda}). Such a table is built once, in the module `Table`{.Agda}, for any relation that determines the set recorded at each index; the hierarchy is the case in which the set recorded at an index is the stage with that index (`IsLset`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章使可构造层级在可构造宇宙内部可见。一个一阶图公式描述记录至某个序数为止各层的表；本章证明可构造层级满足这一图公式，并把这份记录收集成可构造集合 `hierL`{.Agda}，其成员是索引与带该索引的层所构成的有序对 (`hier-in`{.Agda}、`hier-out`{.Agda})。这种表只在模块 `Table`{.Agda} 中构造一次，适用于任何确定每个索引处所记录集合的关系；层级是每个索引处记录的集合恰为带该索引的层的情形 (`IsLset`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能階層を構成可能宇宙の内部から見えるようにする。一階のグラフ論理式が、ある順序数までの各段階を記録する表を記述する。構成可能階層がこのグラフ論理式を満たすことを示し、その記録を構成可能集合 `hierL`{.Agda} に集める。この集合の成員は、添字とその添字をもつ段階の順序対である (`hier-in`{.Agda}、`hier-out`{.Agda})。このような表はモジュール `Table`{.Agda} で一度だけ構成され、各添字で記録される集合を定める任意の関係に適用できる。階層は、各添字で記録される集合がその添字をもつ段階であるという場合である (`IsLset`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Hierarchy {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯; ⟨_⟩♯; hProp♯≡; sepSheaf; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; recΩ
        ; module Connectives )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; ∈-induction; extensionality; PathΩ )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; isSheafL; 𝒟ₒ; Lset; Lset-in; Lset-out; IsOrd )
open import L.Ordinal {ℓ} Ωr using ( mem-ord )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS; isL-𝒟ₒ; extensionalL )
open import L.Axioms.Full {ℓ} Ωr using ( hasReplacementL )
open import L.Recursion {ℓ} Ωr using ( mereFunct )
open import L.Coding.Model {ℓ} Ωr using ( prʟ; prʟ-fst; domAt-intro )
open import L.Coding.HierarchySequence {ℓ} Ωr
  using ( StepAt; StepOf; PowOK; StepAt-in; StepAt-out; StepAt-back; LsetGraphAt; module RecShape )
open import L.Coding.Expressions {ℓ} Ωr using ( sh2 )
```

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open Classical (ΩResizing→Resizing Ωr) using ( extract )

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Table (Entry : V♯ → S → Ω♯ ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Values : S → V♯ → Type (ℓ-suc ℓ)
  Values h B = (c r : S) → c .fst ∈ᵗ B
             → pr (c .fst) (r .fst) ∈ᵗ h .fst → ⟨ Entry (c .fst) r ⟩♯

  Entries : S → V♯ → Type (ℓ-suc ℓ)
  Entries h B = (c : S) → c .fst ∈ᵗ B
              → ∥ (Σ[ r ∶ S ] pr (c .fst) (r .fst) ∈ᵗ h .fst) ∥♯[ ℓ ]

  Domain : S → V♯ → Type (ℓ-suc ℓ)
  Domain h B = (c r : S) → pr (c .fst) (r .fst) ∈ᵗ h .fst → c .fst ∈ᵗ B
```

```agda
  Recorded : V♯ → V♯ → Ω♯ ℓ
  Recorded B z = ∃̃[ c ∶ S ] ((c .fst ∈ B)
    ∧̃ (∃̃[ r ∶ S ] (PathΩ z (pr (c .fst) (r .fst)) ∧̃ Entry (c .fst) r)))

  TableSpec : V♯ → S → Ω♯ ℓ
  TableSpec B h = ∀̃[ z ∶ S ] (((z .fst ∈ h .fst) ⇒̃ Recorded B (z .fst))
                            ∧̃ (Recorded B (z .fst) ⇒̃ (z .fst ∈ h .fst)))

  IsTable : V♯ → S → Type (ℓ-suc ℓ)
  IsTable B h = ⟨ TableSpec B h ⟩♯

  recorded-elim : (B z : V♯) (G : Ω♯ ℓ)
                → ((c r : S) → c .fst ∈ᵗ B → z ≡ pr (c .fst) (r .fst)
                   → ⟨ Entry (c .fst) r ⟩♯ → ⟨ G ⟩♯)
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
  module _ (B : V♯) (h : S) (sp : IsTable B h) where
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
            → pr (c .fst) (r .fst) ≡ pr (d .fst) (t .fst) → ⟨ Entry (d .fst) t ⟩♯
            → ⟨ (c .fst ∈ B) ∧̃ Entry (c .fst) r ⟩♯
      inner c r d t d∈ q e =
          subst (λ x → x ∈ᵗ B) (sym (pr-inj q .fst)) d∈
        , subst2 (λ x y → ⟨ Entry x y ⟩♯) (sym (pr-inj q .fst)) (sym rt) e
        where
        rt : r ≡ t
        rt = Σ≡Prop (λ x → ⟨ isL x ⟩isProp) (pr-inj q .snd)

    table-read : (c r : S) → pr (c .fst) (r .fst) ∈ᵗ h .fst
               → ⟨ (c .fst ∈ B) ∧̃ Entry (c .fst) r ⟩♯
    table-read c r p = recorded-elim B (pr (c .fst) (r .fst))
      ((c .fst ∈ B) ∧̃ Entry (c .fst) r) (inner c r) (toRecorded c r p)

    table-out : Domain h B × Values h B
    table-out = (λ c r p → table-read c r p .fst) , (λ c r _ p → table-read c r p .snd)

    table-in : (c r : S) → c .fst ∈ᵗ B → ⟨ Entry (c .fst) r ⟩♯
             → pr (c .fst) (r .fst) ∈ᵗ h .fst
    table-in c r c∈ e = fromRecorded c r ∣ c , (c∈ , ∣ r , (refl , e) ∣♯) ∣♯
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Build
    (Step : ∀ {n} → Fin n → Fin n → Fin n → Formula S n)
    (step-out : ∀ {n} (v b f : Fin n) (γ : Vec S n) → IsOrd ((lookup b γ) .fst)
              → Values (lookup f γ) ((lookup b γ) .fst)
              → Entries (lookup f γ) ((lookup b γ) .fst)
              → ⟨ γ ⊨ Step v b f ⟩♯ → ⟨ Entry ((lookup b γ) .fst) (lookup v γ) ⟩♯)
    (step-in : ∀ {n} (v b f : Fin n) (γ : Vec S n) → IsOrd ((lookup b γ) .fst)
             → Values (lookup f γ) ((lookup b γ) .fst)
             → Entries (lookup f γ) ((lookup b γ) .fst)
             → ⟨ Entry ((lookup b γ) .fst) (lookup v γ) ⟩♯ → ⟨ γ ⊨ Step v b f ⟩♯)
    (entry-unique : (c : V♯) (r r' : S) → ⟨ Entry c r ⟩♯ → ⟨ Entry c r' ⟩♯ → r ≡ r')
    (entryAt : (A H : S) → IsOrd (A .fst) → Values H (A .fst) → Entries H (A .fst)
             → Σ[ r ∶ S ] ⟨ Entry (A .fst) r ⟩♯)
    where
```
</summary>
<div class="submodule-fold-content">

```agda
    private module A = RecShape Step
    open A using ( ApproxAt; GraphAt; ApproxAt-dom; ApproxAt-value; ApproxAt-step
                 ; ApproxAt-in; GraphOf; Graph-in; Graph-out
                 ; PairGraphAt; PairOf; PairGraph-in; PairGraph-out )
```

```agda
    module _ {n : ℕ} (f a : Fin n) (γ : Vec S n) where
      private
        Value : V♯ → hProp (ℓ-suc ℓ)
        Value u = (⟨ isL u ⟩ → IsOrd u → (r : S)
                  → pr u (r .fst) ∈ᵗ (lookup f γ) .fst → ⟨ Entry u r ⟩♯)
                , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ r → isPropΠ λ _ → ⟨ Entry u r .fst ⟩isProp

        nValue : (u : V♯) → isNull ℓ (Value u)
        nValue u P d g hu ou r p = (Entry u r) .snd P d λ q → g q hu ou r p

      approx-val : ⟨ γ ⊨ ApproxAt f a ⟩♯ → IsOrd ((lookup a γ) .fst)
                 → (c : S) → IsOrd (c .fst) → (r : S)
                 → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst → ⟨ Entry (c .fst) r ⟩♯
      approx-val h oa c = ∈-induction Value nValue go (c .fst) (c .snd)
        where
        go : (u : V♯) → ((t : V♯) → t ∈ᵗ u → ⟨ Value t ⟩) → ⟨ Value u ⟩
        go u IH hu ou r p = step-out zero (suc zero) (sh2 f) (r ∷ d ∷ γ) ou vals ents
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

```agda
    module _ {n : ℕ} (w b : Fin n) (γ : Vec S n) where
      graph-only : ⟨ γ ⊨ GraphAt w b ⟩♯ → IsOrd ((lookup b γ) .fst)
                 → ⟨ Entry ((lookup b γ) .fst) (lookup w γ) ⟩♯
      graph-only h ob = recΩ (Entry ((lookup b γ) .fst) (lookup w γ))
        read (Graph-out w b γ h)
        where
        read : GraphOf w b γ → ⟨ Entry ((lookup b γ) .fst) (lookup w γ) ⟩♯
        read (f , (ha , hs)) = step-out (suc w) (suc b) zero (f ∷ γ) ob vals ents hs
          where
          vals : Values f ((lookup b γ) .fst)
          vals c r c∈ p = approx-val zero (suc b) (f ∷ γ) ha ob c
            (mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈) r p
          ents : Entries f ((lookup b γ) .fst)
          ents = ApproxAt-value zero (suc b) (f ∷ γ) ha

      graph-table : (h : S) → IsOrd ((lookup b γ) .fst)
                  → Values h ((lookup b γ) .fst) → Entries h ((lookup b γ) .fst)
                  → Domain h ((lookup b γ) .fst)
                  → ⟨ Entry ((lookup b γ) .fst) (lookup w γ) ⟩♯ → ⟨ γ ⊨ GraphAt w b ⟩♯
      graph-table h ob vals ents dom e = Graph-in w b γ h approx
        (step-in (suc w) (suc b) zero (h ∷ γ) ob vals ents e)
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
               → ⟨ (r ∷ c ∷ h ∷ γ) ⊨ Step zero (suc zero) (suc (suc zero)) ⟩♯
        onStep c r p = step-in zero (suc zero) (suc (suc zero)) (r ∷ c ∷ h ∷ γ)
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

```agda
    Bundle : V♯ → Type (ℓ-suc ℓ)
    Bundle α = Σ[ h ∶ S ] Σ[ r ∶ S ] (IsTable α h × ⟨ Entry α r ⟩♯)

    opaque
      extractBundle : (B : V♯) → ∥ Bundle B ∥♯[ ℓ ] → Bundle B
      extractBundle B t = hT .fst , (hR .fst , (hT .snd , hR .snd))
        where
        hT : Σ[ h ∶ S ] IsTable B h
        hT = extract isSheafL (λ h → TableSpec B h .fst) (λ h → TableSpec B h .snd)
               (table-unique B) (map♯ (λ b → b .fst , b .snd .snd .fst) t)
        hR : Σ[ r ∶ S ] ⟨ Entry B r ⟩♯
        hR = extract isSheafL (λ r → Entry B r .fst) (λ r → Entry B r .snd)
               (entry-unique B) (map♯ (λ b → b .snd .fst , b .snd .snd .snd) t)
```

```agda
    opaque
      tableBuild : (φ : Formula S 2) → φ ≡ PairGraphAt zero (suc zero)
                 → (α : V♯)
                 → ((δ : V♯) → δ ∈ᵗ α → ⟨ isL δ ⟩ → IsOrd δ → ∥ Bundle δ ∥♯[ ℓ ])
                 → ⟨ isL α ⟩ → IsOrd α → ∥ Bundle α ∥♯[ ℓ ]
      tableBuild φ qφ α IH hα oα = ∣ H , (top .fst , (spec , top .snd)) ∣♯
        where
        A : S
        A = α , hα

        ordOf : (c : S) → c .fst ∈ᵗ α → IsOrd (c .fst)
        ordOf c c∈ = mem-ord {A = α} oα (c .fst) c∈

        bun : (c : S) → c .fst ∈ᵗ α → Bundle (c .fst)
        bun c c∈ = extractBundle (c .fst) (IH (c .fst) c∈ (c .snd) (ordOf c c∈))

        value : (c : S) → c .fst ∈ᵗ α → S
        value c c∈ = bun c c∈ .snd .fst

        valueOK : (c : S) (c∈ : c .fst ∈ᵗ α) → ⟨ Entry (c .fst) (value c c∈) ⟩♯
        valueOK c c∈ = bun c c∈ .snd .snd .snd

        entry : (c : S) → c .fst ∈ᵗ α → S
        entry c c∈ = prʟ c (value c c∈)

        below : (c : S) (c∈ : c .fst ∈ᵗ α) (k : S)
              → ⟨ (value c c∈ ∷ k ∷ c ∷ []) ⊨ GraphAt zero (suc (suc zero)) ⟩♯
        below c c∈ k = graph-table zero (suc (suc zero))
          (value c c∈ ∷ k ∷ c ∷ []) (bun c c∈ .fst) (ordOf c c∈)
          (reads .snd) ents (reads .fst) (valueOK c c∈)
          where
          reads : Domain (bun c c∈ .fst) (c .fst) × Values (bun c c∈ .fst) (c .fst)
          reads = table-out (c .fst) (bun c c∈ .fst) (bun c c∈ .snd .snd .fst)
          ents : Entries (bun c c∈ .fst) (c .fst)
          ents e e∈ = ∣ value e e∈' , table-in (c .fst) (bun c c∈ .fst)
                         (bun c c∈ .snd .snd .fst) e (value e e∈') e∈ (valueOK e e∈') ∣♯
            where
            e∈' : e .fst ∈ᵗ α
            e∈' = oα .fst {x = c .fst} {y = e .fst} e∈ c∈

        holds : (c : S) (c∈ : c .fst ∈ᵗ α) → ⟨ (entry c c∈ ∷ c ∷ []) ⊨ φ ⟩♯
        holds c c∈ = PairGraph-in zero (suc zero) (entry c c∈ ∷ c ∷ []) φ qφ
          (value c c∈) (prʟ-fst c (value c c∈)) (below c c∈ (entry c c∈))

        only : (c : S) (c∈ : c .fst ∈ᵗ α) (k : S)
             → ⟨ (k ∷ c ∷ []) ⊨ φ ⟩♯ → k ≡ entry c c∈
        only c c∈ k h = rec♯ ((k ≡ entry c c∈) , isSetS k (entry c c∈))
          (λ P d g → sepSheaf isSheafL P d k (entry c c∈) g)
          read (PairGraph-out zero (suc zero) (k ∷ c ∷ []) φ qφ h)
          where
          read : PairOf zero (suc zero) (k ∷ c ∷ []) φ qφ → k ≡ entry c c∈
          read (r , (q , hg)) = Σ≡Prop (λ x → ⟨ isL x ⟩isProp)
            ( q
            ∙ cong (pr (c .fst)) (cong (λ p → p .fst) (entry-unique (c .fst) r (value c c∈)
                (graph-only zero (suc (suc zero)) (r ∷ k ∷ c ∷ []) hg (ordOf c c∈))
                (valueOK c c∈)))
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
              , valueOK c c∈ ) ∣♯) ∣♯

        fromRec : (z : S) → ⟨ Recorded α (z .fst) ⟩♯ → z .fst ∈ᵗ H .fst
        fromRec z = recorded-elim α (z .fst) (z .fst ∈ H .fst) toMem
          where
          toMem : (c r : S) → c .fst ∈ᵗ α → z .fst ≡ pr (c .fst) (r .fst)
                → ⟨ Entry (c .fst) r ⟩♯ → z .fst ∈ᵗ H .fst
          toMem c r c∈ q e = subst ⟨_⟩♯ (sym (rep .fst .snd z)) ∣ c , (c∈ , sat) ∣♯
            where
            zEntry : z ≡ entry c c∈
            zEntry = Σ≡Prop (λ x → ⟨ isL x ⟩isProp)
              (q ∙ cong (pr (c .fst)) (cong (λ p → p .fst)
                     (entry-unique (c .fst) r (value c c∈) e (valueOK c c∈)))
                 ∙ sym (prʟ-fst c (value c c∈)))
            sat : ⟨ (z ∷ c ∷ []) ⊨ φ ⟩♯
            sat = subst (λ t → ⟨ (t ∷ c ∷ []) ⊨ φ ⟩♯) (sym zEntry) (holds c c∈)

        spec : IsTable α H
        spec z = toRec z , fromRec z

        top : Σ[ r ∶ S ] ⟨ Entry α r ⟩♯
        top = entryAt A H oα (table-out α H spec .snd)
          (λ c c∈ → ∣ value c c∈ , table-in α H spec c (value c c∈) c∈ (valueOK c c∈) ∣♯)
```

```agda
    private
      Mot : V♯ → hProp (ℓ-suc ℓ)
      Mot α = (⟨ isL α ⟩ → IsOrd α → ∥ Bundle α ∥♯[ ℓ ])
            , isPropΠ λ _ → isPropΠ λ _ → ⟨ ∥ Bundle α ∥♯ₚ[ ℓ ] ⟩isProp

      nMot : (α : V♯) → isNull ℓ (Mot α)
      nMot α P d g hα oα = null∥∥♯ _ P d λ p → g p hα oα

    opaque
      tableAt♯ : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → ∥ Bundle α ∥♯[ ℓ ]
      tableAt♯ = ∈-induction Mot nMot
        (λ α IH → tableBuild (PairGraphAt zero (suc zero)) refl α IH)

    opaque
      tableAt : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → Bundle α
      tableAt α hα oα = extractBundle α (tableAt♯ α hα oα)
```

```agda
    module _ {n : ℕ} (w b : Fin n) (γ : Vec S n) where
      graph-defines : IsOrd ((lookup b γ) .fst)
                    → ⟨ Entry ((lookup b γ) .fst) (lookup w γ) ⟩♯ → ⟨ γ ⊨ GraphAt w b ⟩♯
      graph-defines ob e = graph-table w b γ (T .fst) ob (reads .snd) ents (reads .fst) e
        where
        B : V♯
        B = (lookup b γ) .fst
        T : Bundle B
        T = tableAt B (lookup b γ .snd) ob
        reads : Domain (T .fst) B × Values (T .fst) B
        reads = table-out B (T .fst) (T .snd .snd .fst)
        ents : Entries (T .fst) B
        ents c c∈ = ∣ U .snd .fst , table-in B (T .fst) (T .snd .snd .fst) c (U .snd .fst) c∈
                                     (U .snd .snd .snd) ∣♯
          where
          U : Bundle (c .fst)
          U = tableAt (c .fst) (c .snd) (mem-ord {A = B} ob (c .fst) c∈)
```

</div>
</details>

</div>
</details>

```agda
IsLset : V♯ → S → Ω♯ ℓ
IsLset c z = PathΩ (z .fst) (Lset c)

private module LT = Table IsLset
open LT public using ( Values ) renaming ( IsTable to IsHier )

Entries : S → V♯ → Type (ℓ-suc ℓ)
Entries h B = (c : S) → c .fst ∈ᵗ B → pr (c .fst) (Lset (c .fst)) ∈ᵗ h .fst
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (v b f : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    filled : Values (lookup f γ) ((lookup b γ) .fst) → LT.Entries (lookup f γ) ((lookup b γ) .fst)
           → Entries (lookup f γ) ((lookup b γ) .fst)
    filled vals ents c c∈ = recΩ (pr (c .fst) (Lset (c .fst)) ∈ (lookup f γ) .fst)
      (λ t → subst (λ u → pr (c .fst) u ∈ᵗ (lookup f γ) .fst) (vals c (t .fst) c∈ (t .snd)) (t .snd))
      (ents c c∈)

    ok : IsOrd ((lookup b γ) .fst) → Values (lookup f γ) ((lookup b γ) .fst) → PowOK b f γ
    ok ob vals c z rec = subst (λ u → ⟨ isL (𝒟ₒ u) ⟩)
      (sym (vals c z (rec .fst) (rec .snd)))
      (isL-𝒟ₒ (c .fst) (mem-ord {A = (lookup b γ) .fst} ob (c .fst) (rec .fst)))

    below : IsOrd ((lookup b γ) .fst) → Entries (lookup f γ) ((lookup b γ) .fst)
          → (z : S) → Σ[ δ ∶ V♯ ] ((δ ∈ᵗ (lookup b γ) .fst) × (z .fst ∈ᵗ 𝒟ₒ (Lset δ)))
          → StepOf b f γ z
    below ob ents z (δ , (δ∈ , hz)) = d , (LsetS δ oδ , ((δ∈ , ents d δ∈) , hz))
      where
      oδ : IsOrd δ
      oδ = mem-ord {A = (lookup b γ) .fst} ob δ δ∈
      d : S
      d = δ , isL-trans {x = (lookup b γ) .fst} {y = δ} δ∈ (lookup b γ .snd)

    above : Values (lookup f γ) ((lookup b γ) .fst) → (z : S) → StepOf b f γ z
          → z .fst ∈ᵗ Lset ((lookup b γ) .fst)
    above vals z (c , (w , (rec , hz))) =
      Lset-in ((lookup b γ) .fst) (c .fst) (z .fst) (rec .fst)
        (subst (λ u → z .fst ∈ᵗ 𝒟ₒ u) (vals c w (rec .fst) (rec .snd)) hz)

  step-Lset : IsOrd ((lookup b γ) .fst)
            → Values (lookup f γ) ((lookup b γ) .fst)
            → LT.Entries (lookup f γ) ((lookup b γ) .fst)
            → ⟨ γ ⊨ StepAt v b f ⟩♯ → (lookup v γ) .fst ≡ Lset ((lookup b γ) .fst)
  step-Lset ob vals ents h = extensionality _ _ fwd bwd
    where
    fwd : (x : V♯) → x ∈ᵗ (lookup v γ) .fst → x ∈ᵗ Lset ((lookup b γ) .fst)
    fwd x hx = recΩ (x ∈ Lset ((lookup b γ) .fst))
      (above vals z) (StepAt-out v b f γ h (ok ob vals) z hx)
      where
      z : S
      z = x , isL-trans {x = (lookup v γ) .fst} {y = x} hx (lookup v γ .snd)
    bwd : (x : V♯) → x ∈ᵗ Lset ((lookup b γ) .fst) → x ∈ᵗ (lookup v γ) .fst
    bwd x hx = recΩ (x ∈ (lookup v γ) .fst) put (Lset-out ((lookup b γ) .fst) x hx)
      where
      z : S
      z = x , isL-trans {x = Lset ((lookup b γ) .fst)} {y = x} hx (LsetS ((lookup b γ) .fst) ob .snd)
      put : Σ[ δ ∶ V♯ ] ((δ ∈ᵗ (lookup b γ) .fst) × (x ∈ᵗ 𝒟ₒ (Lset δ))) → x ∈ᵗ (lookup v γ) .fst
      put s = StepAt-back v b f γ h (ok ob vals) z (below ob (filled vals ents) z s)

  step-table : IsOrd ((lookup b γ) .fst)
             → Values (lookup f γ) ((lookup b γ) .fst)
             → LT.Entries (lookup f γ) ((lookup b γ) .fst)
             → (lookup v γ) .fst ≡ Lset ((lookup b γ) .fst)
             → ⟨ γ ⊨ StepAt v b f ⟩♯
  step-table ob vals ents q = StepAt-in v b f γ (ok ob vals) into back
    where
    into : (z : S) → z .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ z ∥♯[ ℓ ]
    into z hz = map♯ (below ob (filled vals ents) z)
      (Lset-out ((lookup b γ) .fst) (z .fst) (subst (z .fst ∈ᵗ_) q hz))
    back : (z : S) → StepOf b f γ z → z .fst ∈ᵗ (lookup v γ) .fst
    back z s = subst (z .fst ∈ᵗ_) (sym q) (above vals z s)
```

</div>
</details>

```agda
private
  lset-unique : (c : V♯) (r r' : S) → ⟨ IsLset c r ⟩♯ → ⟨ IsLset c r' ⟩♯ → r ≡ r'
  lset-unique c r r' p q = Σ≡Prop (λ x → ⟨ isL x ⟩isProp) (p ∙ sym q)

  lsetAt : (A H : S) → IsOrd (A .fst) → Values H (A .fst) → LT.Entries H (A .fst)
         → Σ[ r ∶ S ] ⟨ IsLset (A .fst) r ⟩♯
  lsetAt A H oA _ _ = LsetS (A .fst) oA , refl

private module LB = LT.Build StepAt step-Lset step-table lset-unique lsetAt
```

```agda
hierL : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → S
hierL α hα oα = LB.tableAt α hα oα .fst

hierL-spec : (α : V♯) (hα : ⟨ isL α ⟩) (oα : IsOrd α) → IsHier α (hierL α hα oα)
hierL-spec α hα oα = LB.tableAt α hα oα .snd .snd .fst
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : V♯) (oB : IsOrd B) (h : S) (sp : IsHier B h) where
```
</summary>
<div class="submodule-fold-content">

```agda
  hier-out : (c z : S) → pr (c .fst) (z .fst) ∈ᵗ h .fst → (c .fst ∈ᵗ B) × (z .fst ≡ Lset (c .fst))
  hier-out = LT.table-read B h sp

  hier-in : (c : S) → c .fst ∈ᵗ B → pr (c .fst) (Lset (c .fst)) ∈ᵗ h .fst
  hier-in c c∈ = LT.table-in B h sp c (LsetS (c .fst) (mem-ord {A = B} oB (c .fst) c∈)) c∈ refl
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
  Lset-only : ⟨ γ ⊨ LsetGraphAt w b ⟩♯ → IsOrd ((lookup b γ) .fst)
            → (lookup w γ) .fst ≡ Lset ((lookup b γ) .fst)
  Lset-only = LB.graph-only w b γ

  Lset-defines : IsOrd ((lookup b γ) .fst)
               → (lookup w γ) .fst ≡ Lset ((lookup b γ) .fst)
               → ⟨ γ ⊨ LsetGraphAt w b ⟩♯
  Lset-defines = LB.graph-defines w b γ
```

</div>
</details>
