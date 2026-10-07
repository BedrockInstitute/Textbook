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
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter makes the constructible hierarchy visible from inside the constructible universe. A first-order graph describes tables that record the stages up to an ordinal; the chapter shows that the tower satisfies this graph, and collects the record into the constructible set `hierL`{.Agda}, whose members are the pairs of an index and the stage with that index (`hier-in`{.Agda}, `hier-out`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章使可构造层级在可构造宇宙内部可见。一个一阶图公式描述记录至某个序数为止各层的表；本章证明可构造层级满足这一图公式，并把这份记录收集成可构造集合 `hierL`{.Agda}，其成员是索引与带该索引的层所构成的有序对 (`hier-in`{.Agda}、`hier-out`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能階層を構成可能宇宙の内部から見えるようにする。一階のグラフ論理式が、ある順序数までの各段階を記録する表を記述する。構成可能階層がこのグラフ論理式を満たすことを示し、その記録を構成可能集合 `hierL`{.Agda} に集める。この集合の成員は、添字とその添字をもつ段階の順序対である (`hier-in`{.Agda}、`hier-out`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Hierarchy {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; Ω♯; ⟨_⟩♯; isSetHProp♯; hProp♯≡; sepHProp♯
        ; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯; map♯; glueSheaf; glueSheaf-β; sepSheaf
        ; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ}
  using ( V♯; _∈_; sep; trunc; 𝒮ᵥ; ∈-induction; extensionality; Path♯; nullPath )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; isSheafL; 𝒟ₒ; Lset; Lset-in; Lset-out; IsOrd )
open import L.Ordinal {ℓ} Ωr using ( mem-ord )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS; isL-𝒟ₒ )
open import L.Axioms.Full {ℓ} Ωr using ( hasReplacementL )
open import L.Recursion {ℓ} Ωr using ( mereFunct )
open import L.Coding.Model {ℓ} Ωr using ( prʟ; prʟ-fst; domAt-intro )
open import L.Coding.HierarchySequence {ℓ} Ωr
  using ( StepAt; StepOf; PowOK; StepAt-in; StepAt-out; StepAt-back
        ; ApproxAt; ApproxAt-dom; ApproxAt-value; ApproxAt-step; ApproxAt-in
        ; LsetGraphAt; LsetGraph-in; LsetGraph-out; GraphOf
        ; PairGraphAt; PairOf; PairGraph-in; PairGraph-out )
```

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )

private
  sh2 : ∀ {n} → Fin n → Fin (suc (suc n))
  sh2 i = suc (suc i)
```

```agda
Values : S → V♯ → Type (ℓ-suc ℓ)
Values h B = (c z : S) → c .fst ∈ᵗ B → pr (c .fst) (z .fst) ∈ᵗ h .fst → z .fst ≡ Lset (c .fst)

Entries : S → V♯ → Type (ℓ-suc ℓ)
Entries h B = (c : S) → c .fst ∈ᵗ B → pr (c .fst) (Lset (c .fst)) ∈ᵗ h .fst

Domain : S → V♯ → Type (ℓ-suc ℓ)
Domain h B = (c z : S) → pr (c .fst) (z .fst) ∈ᵗ h .fst → c .fst ∈ᵗ B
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

  step-Lset : ⟨ γ ⊨ StepAt v b f ⟩♯ → IsOrd ((lookup b γ) .fst)
            → Values (lookup f γ) ((lookup b γ) .fst)
            → Entries (lookup f γ) ((lookup b γ) .fst)
            → (lookup v γ) .fst ≡ Lset ((lookup b γ) .fst)
  step-Lset h ob vals ents = extensionality _ _ fwd bwd
    where
    fwd : (x : V♯) → x ∈ᵗ (lookup v γ) .fst → x ∈ᵗ Lset ((lookup b γ) .fst)
    fwd x hx = rec♯ ((x ∈ Lset ((lookup b γ) .fst)) .fst) ((x ∈ Lset ((lookup b γ) .fst)) .snd)
      (above vals z) (StepAt-out v b f γ h (ok ob vals) z hx)
      where
      z : S
      z = x , isL-trans {x = (lookup v γ) .fst} {y = x} hx (lookup v γ .snd)
    bwd : (x : V♯) → x ∈ᵗ Lset ((lookup b γ) .fst) → x ∈ᵗ (lookup v γ) .fst
    bwd x hx = rec♯ ((x ∈ (lookup v γ) .fst) .fst) ((x ∈ (lookup v γ) .fst) .snd) put
      (Lset-out ((lookup b γ) .fst) x hx)
      where
      z : S
      z = x , isL-trans {x = Lset ((lookup b γ) .fst)} {y = x} hx (LsetS ((lookup b γ) .fst) ob .snd)
      put : Σ[ δ ∶ V♯ ] ((δ ∈ᵗ (lookup b γ) .fst) × (x ∈ᵗ 𝒟ₒ (Lset δ))) → x ∈ᵗ (lookup v γ) .fst
      put s = StepAt-back v b f γ h (ok ob vals) z (below ob ents z s)

  step-table : IsOrd ((lookup b γ) .fst)
             → Values (lookup f γ) ((lookup b γ) .fst)
             → Entries (lookup f γ) ((lookup b γ) .fst)
             → (lookup v γ) .fst ≡ Lset ((lookup b γ) .fst)
             → ⟨ γ ⊨ StepAt v b f ⟩♯
  step-table ob vals ents q = StepAt-in v b f γ (ok ob vals) into back
    where
    into : (z : S) → z .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ z ∥♯[ ℓ ]
    into z hz = map♯ (below ob ents z)
      (Lset-out ((lookup b γ) .fst) (z .fst) (subst (z .fst ∈ᵗ_) q hz))
    back : (z : S) → StepOf b f γ z → z .fst ∈ᵗ (lookup v γ) .fst
    back z s = subst (z .fst ∈ᵗ_) (sym q) (above vals z s)
```

</div>
</details>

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
    Value u = (⟨ isL u ⟩ → (z : S) → pr u (z .fst) ∈ᵗ (lookup f γ) .fst → z .fst ≡ Lset u)
            , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → trunc _ _

    nullValue : (u : V♯) → isNull ℓ (Value u)
    nullValue u P d g hu z p = sep P d _ _ λ q → g q hu z p

  approx-val : ⟨ γ ⊨ ApproxAt f a ⟩♯ → IsOrd ((lookup a γ) .fst)
             → (x z : S) → pr (x .fst) (z .fst) ∈ᵗ (lookup f γ) .fst → z .fst ≡ Lset (x .fst)
  approx-val h oa x = ∈-induction Value nullValue go (x .fst) (x .snd)
    where
    go : (u : V♯) → ((t : V♯) → t ∈ᵗ u → ⟨ Value t ⟩) → ⟨ Value u ⟩
    go u IH hu z p = step-Lset zero (suc zero) (sh2 f) (z ∷ d ∷ γ)
      (ApproxAt-step f a γ h d z p) ou vals ents
      where
      d : S
      d = u , hu
      u∈a : u ∈ᵗ (lookup a γ) .fst
      u∈a = ApproxAt-dom f a γ h d z p
      ou : IsOrd u
      ou = mem-ord {A = (lookup a γ) .fst} oa u u∈a
      vals : Values (lookup f γ) u
      vals c y c∈ q = IH (c .fst) c∈ (c .snd) y q
      ents : Entries (lookup f γ) u
      ents c c∈ = rec♯ ((pr (c .fst) (Lset (c .fst)) ∈ (lookup f γ) .fst) .fst)
        ((pr (c .fst) (Lset (c .fst)) ∈ (lookup f γ) .fst) .snd) named
        (ApproxAt-value f a γ h c (oa .fst {x = u} {y = c .fst} c∈ u∈a))
        where
        named : Σ[ y ∶ S ] (pr (c .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)
              → pr (c .fst) (Lset (c .fst)) ∈ᵗ (lookup f γ) .fst
        named (y , q) = subst (λ t → pr (c .fst) t ∈ᵗ (lookup f γ) .fst) (IH (c .fst) c∈ (c .snd) y q) q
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
  Lset-only h ob = rec♯ (Path♯ _ _) (nullPath _ _) read (LsetGraph-out w b γ h)
    where
    read : GraphOf w b γ → (lookup w γ) .fst ≡ Lset ((lookup b γ) .fst)
    read (f , (ha , hs)) = step-Lset (suc w) (suc b) zero (f ∷ γ) hs ob vals ents
      where
      vals : Values f ((lookup b γ) .fst)
      vals c z _ p = approx-val zero (suc b) (f ∷ γ) ha ob c z p
      ents : Entries f ((lookup b γ) .fst)
      ents c c∈ = rec♯ ((pr (c .fst) (Lset (c .fst)) ∈ f .fst) .fst)
        ((pr (c .fst) (Lset (c .fst)) ∈ f .fst) .snd) named
        (ApproxAt-value zero (suc b) (f ∷ γ) ha c c∈)
        where
        named : Σ[ y ∶ S ] (pr (c .fst) (y .fst) ∈ᵗ f .fst) → pr (c .fst) (Lset (c .fst)) ∈ᵗ f .fst
        named (y , q) = subst (λ t → pr (c .fst) t ∈ᵗ f .fst) (approx-val zero (suc b) (f ∷ γ) ha ob c y q) q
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
  graph-table : (h : S) → IsOrd ((lookup b γ) .fst)
              → Values h ((lookup b γ) .fst) → Entries h ((lookup b γ) .fst)
              → Domain h ((lookup b γ) .fst)
              → (lookup w γ) .fst ≡ Lset ((lookup b γ) .fst)
              → ⟨ γ ⊨ LsetGraphAt w b ⟩♯
  graph-table h ob vals ents dom q = LsetGraph-in w b γ h approx
    (step-table (suc w) (suc b) zero (h ∷ γ) ob vals ents q)
    where
    onDom : (c : S)
          → (∥ Σ[ y ∶ S ] (pr (c .fst) (y .fst) ∈ᵗ h .fst) ∥♯[ ℓ ] → c .fst ∈ᵗ (lookup b γ) .fst)
          × (c .fst ∈ᵗ (lookup b γ) .fst → ∥ Σ[ y ∶ S ] (pr (c .fst) (y .fst) ∈ᵗ h .fst) ∥♯[ ℓ ])
    onDom c = rec♯ ((c .fst ∈ (lookup b γ) .fst) .fst) ((c .fst ∈ (lookup b γ) .fst) .snd)
                (λ t → dom c (t .fst) (t .snd))
            , (λ c∈ → ∣ LsetS (c .fst) (mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈) , ents c c∈ ∣♯)
    onStep : (c y : S) → pr (c .fst) (y .fst) ∈ᵗ h .fst
           → ⟨ (y ∷ c ∷ h ∷ γ) ⊨ StepAt zero (suc zero) (suc (suc zero)) ⟩♯
    onStep c y p = step-table zero (suc zero) (suc (suc zero)) (y ∷ c ∷ h ∷ γ)
      oc vals' ents' (vals c y c∈ p)
      where
      c∈ : c .fst ∈ᵗ (lookup b γ) .fst
      c∈ = dom c y p
      oc : IsOrd (c .fst)
      oc = mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈
      vals' : Values h (c .fst)
      vals' e t _ r = vals e t (dom e t r) r
      ents' : Entries h (c .fst)
      ents' e e∈ = ents e (ob .fst {x = c .fst} {y = e .fst} e∈ c∈)
    approx : ⟨ (h ∷ γ) ⊨ ApproxAt zero (suc b) ⟩♯
    approx = ApproxAt-in zero (suc b) (h ∷ γ) (domAt-intro zero (suc b) (h ∷ γ) onDom) onStep
```

</div>
</details>

```agda
Recorded : V♯ → V♯ → Ω♯ ℓ
Recorded B z = ∥ Σ[ c ∶ S ] ((c .fst ∈ᵗ B) × (z ≡ pr (c .fst) (Lset (c .fst)))) ∥♯ₚ[ ℓ ] , isNull∥∥♯ _

IsHier : V♯ → S → Type (ℓ-suc (ℓ-suc ℓ))
IsHier B h = (z : S) → (z .fst ∈ h .fst) ≡ Recorded B (z .fst)

HierOf : V♯ → Type (ℓ-suc (ℓ-suc ℓ))
HierOf B = Σ[ h ∶ S ] IsHier B h

private
  isPropIsHier : (B : V♯) (h : S) → isProp (IsHier B h)
  isPropIsHier B h = isPropΠ λ _ → isSetHProp♯ ℓ (ℓ-suc ℓ) _ _

  isPropHierOf : (B : V♯) → isProp (HierOf B)
  isPropHierOf B (h , sp) (h' , sp') = Σ≡Prop (isPropIsHier B)
    (Σ≡Prop (λ v → isL v .snd) (extensionality (h .fst) (h' .fst) (move h h' sp sp') (move h' h sp' sp)))
    where
    move : (k k' : S) → IsHier B k → IsHier B k' → (x : V♯) → x ∈ᵗ k .fst → x ∈ᵗ k' .fst
    move k k' s s' x x∈ = subst ⟨_⟩♯ (sym (s' z)) (subst ⟨_⟩♯ (s z) x∈)
      where
      z : S
      z = x , isL-trans {x = k .fst} {y = x} x∈ (k .snd)

  HierOfₚ : V♯ → hProp (ℓ-suc (ℓ-suc ℓ))
  HierOfₚ B = HierOf B , isPropHierOf B

  nullHierOf : (B : V♯) → isNull ℓ (HierOfₚ B)
  nullHierOf B P d f = g , spec
    where
    g : S
    g = glueSheaf isSheafL P d (λ p → f p .fst)
    spec : IsHier B g
    spec z = sepHProp♯ P d _ _ λ p →
      cong (λ k → z .fst ∈ k .fst) (glueSheaf-β isSheafL P d (λ p → f p .fst) p) ∙ f p .snd z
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
  hier-out c z p = rec♯ (((c .fst ∈ B) .fst) ∧ Path♯ (z .fst) (Lset (c .fst)))
    (null∧ ℓ ((c .fst ∈ B) .fst) (Path♯ (z .fst) (Lset (c .fst))) ((c .fst ∈ B) .snd) (nullPath _ _))
    read (subst ⟨_⟩♯ (sp k) p)
    where
    k : S
    k = pr (c .fst) (z .fst) , isL-trans {x = h .fst} {y = pr (c .fst) (z .fst)} p (h .snd)
    read : Σ[ d ∶ S ] ((d .fst ∈ᵗ B) × (pr (c .fst) (z .fst) ≡ pr (d .fst) (Lset (d .fst))))
         → (c .fst ∈ᵗ B) × (z .fst ≡ Lset (c .fst))
    read (d , (d∈ , eq)) =
        subst (_∈ᵗ B) (sym (pr-inj eq .fst)) d∈
      , (pr-inj eq .snd ∙ cong Lset (sym (pr-inj eq .fst)))

  hier-in : (c : S) → c .fst ∈ᵗ B → pr (c .fst) (Lset (c .fst)) ∈ᵗ h .fst
  hier-in c c∈ = subst (_∈ᵗ h .fst) (prʟ-fst c (LsetS (c .fst) oc))
    (subst ⟨_⟩♯ (sym (sp k)) ∣ c , (c∈ , prʟ-fst c (LsetS (c .fst) oc)) ∣♯)
    where
    oc : IsOrd (c .fst)
    oc = mem-ord {A = B} oB (c .fst) c∈
    k : S
    k = prʟ c (LsetS (c .fst) oc)
```

</div>
</details>

```agda
opaque
  hierAt : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → HierOf α
  hierAt = ∈-induction Z nullZ (build (PairGraphAt zero (suc zero)) refl)
    where
    Z : V♯ → hProp (ℓ-suc (ℓ-suc ℓ))
    Z α = (⟨ isL α ⟩ → IsOrd α → HierOf α) , isPropΠ λ _ → isPropΠ λ _ → isPropHierOf α
    nullZ : (α : V♯) → isNull ℓ (Z α)
    nullZ α P d g hα oα = nullHierOf α P d λ p → g p hα oα

    build : (φ : Formula S 2) → φ ≡ PairGraphAt zero (suc zero)
          → (α : V♯)
          → ((δ : V♯) → δ ∈ᵗ α → ⟨ isL δ ⟩ → IsOrd δ → HierOf δ)
          → ⟨ isL α ⟩ → IsOrd α → HierOf α
    build φ qφ α IH hα oα = r .fst .fst , spec
      where
      A : S
      A = α , hα

      value : (c : S) → c .fst ∈ᵗ α → S
      value c c∈ = LsetS (c .fst) (mem-ord {A = α} oα (c .fst) c∈)

      entry : (c : S) → c .fst ∈ᵗ α → S
      entry c c∈ = prʟ c (value c c∈)

      below : (c : S) (c∈ : c .fst ∈ᵗ α) (k : S)
            → ⟨ (value c c∈ ∷ k ∷ c ∷ []) ⊨ LsetGraphAt zero (suc (suc zero)) ⟩♯
      below c c∈ k = graph-table zero (suc (suc zero)) (value c c∈ ∷ k ∷ c ∷ [])
        (hc .fst) oc
        (λ d z _ p → hier-out (c .fst) oc (hc .fst) (hc .snd) d z p .snd)
        (hier-in (c .fst) oc (hc .fst) (hc .snd))
        (λ d z p → hier-out (c .fst) oc (hc .fst) (hc .snd) d z p .fst)
        refl
        where
        oc : IsOrd (c .fst)
        oc = mem-ord {A = α} oα (c .fst) c∈
        hc : HierOf (c .fst)
        hc = IH (c .fst) c∈ (c .snd) oc

      holds : (c : S) (c∈ : c .fst ∈ᵗ α) → ⟨ (entry c c∈ ∷ c ∷ []) ⊨ φ ⟩♯
      holds c c∈ = PairGraph-in zero (suc zero) (entry c c∈ ∷ c ∷ []) φ qφ
        (value c c∈) (prʟ-fst c (value c c∈)) (below c c∈ (entry c c∈))

      only : (c : S) (c∈ : c .fst ∈ᵗ α) (k : S) → ⟨ (k ∷ c ∷ []) ⊨ φ ⟩♯ → k ≡ entry c c∈
      only c c∈ k h = rec♯ ((k ≡ entry c c∈) , isSetS k (entry c c∈))
        (λ P d f → sepSheaf isSheafL P d k (entry c c∈) f) read
        (PairGraph-out zero (suc zero) (k ∷ c ∷ []) φ qφ h)
        where
        read : PairOf zero (suc zero) (k ∷ c ∷ []) φ qφ → k ≡ entry c c∈
        read (z , (q , hg)) = Σ≡Prop (λ t → (isL t) .snd)
          ( q
          ∙ cong (pr (c .fst)) (Lset-only zero (suc (suc zero)) (z ∷ k ∷ c ∷ []) hg
                                  (mem-ord {A = α} oα (c .fst) c∈))
          ∙ sym (prʟ-fst c (value c c∈)) )

      fc : (c : S) → ⟨ c ∈ˢ A ⟩♯ → isContr (Σ[ k ∶ S ] ⟨ (k ∷ c ∷ []) ⊨ φ ⟩♯)
      fc c c∈ = mereFunct φ c ∣ entry c c∈ , (holds c c∈ , only c c∈) ∣♯

      r : isContr (SetOf (λ z → ∃̃[ c ∶ S ] (c ∈ˢ A) ∧̃ ((z ∷ c ∷ []) ⊨ φ)))
      r = hasReplacementL A φ fc

      spec : IsHier α (r .fst .fst)
      spec z = hProp♯≡ toRec fromRec
        where
        toRec : z .fst ∈ᵗ (r .fst .fst) .fst → ⟨ Recorded α (z .fst) ⟩♯
        toRec hz = map♯ conv (subst ⟨_⟩♯ (r .fst .snd z) hz)
          where
          conv : Σ[ c ∶ S ] (⟨ c ∈ˢ A ⟩♯ × ⟨ (z ∷ c ∷ []) ⊨ φ ⟩♯)
               → Σ[ c ∶ S ] ((c .fst ∈ᵗ α) × (z .fst ≡ pr (c .fst) (Lset (c .fst))))
          conv (c , (c∈ , hp)) = c , (c∈ , cong (λ p → p .fst) (only c c∈ z hp) ∙ prʟ-fst c (value c c∈))
        fromRec : ⟨ Recorded α (z .fst) ⟩♯ → z .fst ∈ᵗ (r .fst .fst) .fst
        fromRec hz = subst ⟨_⟩♯ (sym (r .fst .snd z)) (map♯ conv hz)
          where
          conv : Σ[ c ∶ S ] ((c .fst ∈ᵗ α) × (z .fst ≡ pr (c .fst) (Lset (c .fst))))
               → Σ[ c ∶ S ] (⟨ c ∈ˢ A ⟩♯ × ⟨ (z ∷ c ∷ []) ⊨ φ ⟩♯)
          conv (c , (c∈ , eq)) = c , (c∈ , subst (λ t → ⟨ (t ∷ c ∷ []) ⊨ φ ⟩♯) (sym zeq) (holds c c∈))
            where
            zeq : z ≡ entry c c∈
            zeq = Σ≡Prop (λ t → (isL t) .snd) (eq ∙ sym (prʟ-fst c (value c c∈)))

hierL : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → S
hierL α hα oα = hierAt α hα oα .fst

hierL-spec : (α : V♯) (hα : ⟨ isL α ⟩) (oα : IsOrd α) → IsHier α (hierL α hα oα)
hierL-spec α hα oα = hierAt α hα oα .snd
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (w b : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Lset-defines : IsOrd ((lookup b γ) .fst)
               → (lookup w γ) .fst ≡ Lset ((lookup b γ) .fst)
               → ⟨ γ ⊨ LsetGraphAt w b ⟩♯
  Lset-defines ob q = graph-table w b γ H ob
    (λ c z _ p → hier-out ((lookup b γ) .fst) ob H sp c z p .snd)
    (hier-in ((lookup b γ) .fst) ob H sp)
    (λ c z p → hier-out ((lookup b γ) .fst) ob H sp c z p .fst)
    q
    where
    H : S
    H = hierL ((lookup b γ) .fst) (lookup b γ .snd) ob
    sp : IsHier ((lookup b γ) .fst) H
    sp = hierL-spec ((lookup b γ) .fst) (lookup b γ .snd) ob
```

</div>
</details>

