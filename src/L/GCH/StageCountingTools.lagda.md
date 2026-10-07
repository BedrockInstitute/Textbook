```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The counting tools for infinite constructible stages
<!--zh-->
# 计数无穷可构造层的工具
<!--ja-->
# 無限な構成可能段階を数える道具
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter supplies two tools for counting infinite constructible stages: a coded injection of the limit stage `Lω`{.Agda} into the natural numbers of the constructible universe (`limit-stage-counted`{.Agda}), and a way to lift a coded injection to the sets of finite sequences over its domain and codomain (`seq-map`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章为计数无穷可构造层提供两件工具：把极限层 `Lω`{.Agda} 编码单射到可构造宇宙的自然数 (`limit-stage-counted`{.Agda})，以及把一个编码单射提升到其定义域与值域上的有限序列之集 (`seq-map`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、無限な構成可能段階を数えるための二つの道具を与える。極限段階 `Lω`{.Agda} から構成可能宇宙の自然数への符号化された単射 (`limit-stage-counted`{.Agda}) と、符号化された単射をその定義域と値域の上の有限列の集合へ持ち上げる方法 (`seq-map`{.Agda}) である。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.StageCountingTools {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; isNull; null∧; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; module Connectives; recΩ; absurd♯ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _≐_; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj; extract⟪⟫ )
open import V.Constructions {ℓ} Ωr using ( ω; sucV; #_; ∈sucV-inl; self∈sucV )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #-inj′; #mono )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; Lset→isL )
open import L.Ordinal {ℓ} Ωr using ( ∈#-elim; mem-ord; ω-ord )
open import L.Ordinal.Linear {ℓ} Ωr using ( ord-tri )
open import L.Ordinal.Stages {ℓ} Ωr using ( suc∈or≡; isL-ord )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.Axioms.Infinity {ℓ} Ωr using ( ωʟ )
open import L.Coding.Model {ℓ} Ωr
  using ( prʟ; prʟ-fst; svAt; svAt-in; svAt-out; domAt; domAt-in; domAt-out
        ; domAt-intro; appAt; appAt-adequate; envOverAt; envOverAt-transport )
open import L.Coding.Expressions {ℓ} Ωr using ( numL )
open import L.Coding.Injection {ℓ} Ωr
  using ( injAt; injAt-in; injAt-out; module Small )
open import L.Coding.Environment {ℓ} Ωr using ( env; lookup-spec )
open import L.Coding.EnvironmentSet {ℓ} Ωr
  using ( Ix; envS; envSet-in; envSet-out; envOver; module Recover )
open import L.Choice.NameComparison {ℓ} Ωr using ( domAt-numeral; domAt-fill )
open import L.Choice.StageOrders {ℓ} Ωr
  using ( carry; orderData; orderData-step; famStep-rel; orderAt; relOf; birth-mem; module Family )
  renaming ( Mem to MemOf )
open import L.Choice.OrderTable {ℓ} Ωr using ( Related; IsRel; ixRel-rep; ixRel-fill; related-elim )
open import L.Choice.InternalWellOrder {ℓ} Ωr using ( relL; relL-spec )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯; lt; eq; gt ) renaming ( Tri to TriW )
open import L.Recursion {ℓ} Ωr using ( Recursion; module Of; mereFunct )
open import L.Cardinal {ℓ} Ωr using ( InjCode; InjL )
open import L.InjectionComposition {ℓ} Ωr
  using ( inclusion-coded; injl-trans; appC; appC-adequate; ω-limit
        ; numeral-into-ω; numeral-into-ω-inj )
open import L.DefinableInjection {ℓ} Ωr using ( DefinableMap; module Inj )
open import L.GCH.FiniteSequenceCoding {ℓ} Ωr using ( seqL; seqL-in; seqL-out )
open import L.Ordinal.SquareLaw {ℓ} Ωr using ( module FiniteBase )
open import L.Choice.FiniteStageOrders {ℓ} Ωr
  using ( Tally; StageOrder; stageOrder; finiteStage )  -- lint-agda: keep (StageOrder used as the projection qualifier)
open import L.GCH.OrderType {ℓ} Ωr using ( Holds; module Code )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧̃_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
open import Cubical.Foundations.HLevels using ( isPropΠ3 )
open import Cubical.Data.FinData using ( inj-toℕ )
import Cubical.Data.Fin.Base as FB
open import Cubical.Data.Nat.Order using ( _<_ )
open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )
open FiniteBase using ( fromFin; fromFin-inj; no-inj-Fin; finChoice )
```

```agda
private
  recPath : ∀ {ℓx} {X : Type ℓx} {x y : V♯} → (X → x ≡ y) → ∥ X ∥♯[ ℓ ] → x ≡ y
  recPath {x = x} {y} f t = rec♯ ((x ≡ y) , trunc x y) (nullPath x y) f t
```

```agda
nn : ℕ → S
nn k = # k , numL k
```

```agda
private
  i0 : ∀ {k} → Fin (suc k)
  i0 = zero
  i1 : ∀ {k} → Fin (suc (suc k))
  i1 = suc i0
  i2 : ∀ {k} → Fin (suc (suc (suc k)))
  i2 = suc i1
  i3 : ∀ {k} → Fin (suc (suc (suc (suc k))))
  i3 = suc i2
  i4 : ∀ {k} → Fin (suc (suc (suc (suc (suc k)))))
  i4 = suc i3
  i5 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc k))))))
  i5 = suc i4
  i6 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc k)))))))
  i6 = suc i5
```

```agda
env-len : (E : S) {n n' : ℕ} (h : Fin n → V♯) (h' : Fin n' → V♯)
        → ((i : Fin n) → ⟨ isL (h i) ⟩) → ((i : Fin n') → ⟨ isL (h' i) ⟩)
        → E .fst ≡ env h → E .fst ≡ env h' → n ≡ n'
env-len E {n} {n'} h h' cg cg' q q' =
  #-inj′ (domAt-numeral (suc zero) zero (nn n ∷ E ∷ []) n' h' cg' q'
            (domAt-fill (suc zero) zero (nn n ∷ E ∷ []) n h cg q refl))

env-pt : {n : ℕ} (h h' : Fin n → V♯) → env h ≡ env h' → (i : Fin n) → h i ≡ h' i
env-pt h h' q i = subst ⟨_⟩♯ (lookup-spec h' i (h i))
  (subst (λ w → pr (# (toℕ i)) (h i) ∈ᵗ w) q
    (subst ⟨_⟩♯ (sym (lookup-spec h i (h i))) refl))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SeqMap (A B E : S)
              (sv : ⟨ (E ∷ A ∷ []) ⊨ svAt zero ⟩♯)
              (dm : ⟨ (E ∷ A ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
              (ij : ⟨ (E ∷ A ∷ []) ⊨ injAt zero ⟩♯)
              (ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ E .fst
                   → y .fst ∈ᵗ B .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module Sm = Small E A B sv dm ij ran using ( at; fib; small; small-inj; module E )

  opaque
    f : ⟪ A .fst ⟫ → ⟪ B .fst ⟫
    f = Sm.small

    f-graph : (m : ⟪ A .fst ⟫)
            → pr (⟪ A .fst ⟫↪ m) (⟪ B .fst ⟫↪ (f m)) ∈ᵗ E .fst
    f-graph m = subst (λ w → pr (⟪ A .fst ⟫↪ m) w ∈ᵗ E .fst)
      (sym (Sm.fib m .snd)) (Sm.E.toFun-graph (Sm.at m))

    f-inj : (m n : ⟪ A .fst ⟫) → f m ≡ f n → m ≡ n
    f-inj = Sm.small-inj
```

```agda
  vA : {n : ℕ} → Ix A n → Fin n → V♯
  vA g i = ⟪ A .fst ⟫↪ (g i)

  vB : {n : ℕ} → Ix B n → Fin n → V♯
  vB h i = ⟪ B .fst ⟫↪ (h i)

  fg : {n : ℕ} → Ix A n → Ix B n
  fg g i = f (g i)

  isLA : {n : ℕ} (g : Ix A n) (i : Fin n) → ⟨ isL (vA g i) ⟩
  isLA g i = isL-trans {x = A .fst} {y = vA g i} (member (A .fst) (g i)) (A .snd)

  isLB : {n : ℕ} (h : Ix B n) (i : Fin n) → ⟨ isL (vB h i) ⟩
  isLB h i = isL-trans {x = B .fst} {y = vB h i} (member (B .fst) (h i)) (B .snd)
```

```agda
  Ent : (y s i : S) → Type (ℓ-suc ℓ)
  Ent y s i = ∥ Σ[ u ∶ S ] Σ[ v ∶ S ]
      ( pr (i .fst) (u .fst) ∈ᵗ s .fst
      × pr (i .fst) (v .fst) ∈ᵗ y .fst
      × pr (u .fst) (v .fst) ∈ᵗ E .fst ) ∥♯[ ℓ ]

  Wit : (y s : S) → Type (ℓ-suc ℓ)
  Wit y s = ∥ Σ[ n ∶ S ]
      ( ⟨ (n ∷ y ∷ s ∷ []) ⊨ domAt i2 i0 ⟩♯
      × ⟨ (B ∷ n ∷ y ∷ s ∷ []) ⊨ envOverAt i2 i1 i0 ⟩♯
      × ((i : S) → i .fst ∈ᵗ n .fst → Ent y s i) ) ∥♯[ ℓ ]
```

```agda
  opaque
    private
      entFo : Formula S 5
      entFo = ∃̇ (∃̇ ( appAt i6 i2 i1 ∧̇ appAt i5 i2 i0 ∧̇ appC E i1 i0 ))

    fo : Formula S 2
    fo = ∃̇ ( domAt i2 i0
           ∧̇ ∃̇ ( (var i0 ≐ con B)
                ∧̇ envOverAt i2 i1 i0
                ∧̇ ∀̇∈ (var i1) entFo ) )
```

```agda
    private
      entOut : (y s n b i : S) → ⟨ (i ∷ b ∷ n ∷ y ∷ s ∷ []) ⊨ entFo ⟩♯ → Ent y s i
      entOut y s n b i h = bind♯ h (λ { (u , hv) →
        bind♯ hv (λ { (v , (h1 , (h2 , h3))) →
          let γ = v ∷ u ∷ i ∷ b ∷ n ∷ y ∷ s ∷ [] in
          ∣ u , v
          , ( subst ⟨_⟩♯ (appAt-adequate i6 i2 i1 γ) h1
            , subst ⟨_⟩♯ (appAt-adequate i5 i2 i0 γ) h2
            , subst ⟨_⟩♯ (appC-adequate E i1 i0 γ) h3 ) ∣♯ }) })

      entIn : (y s n i : S) → Ent y s i → ⟨ (i ∷ B ∷ n ∷ y ∷ s ∷ []) ⊨ entFo ⟩♯
      entIn y s n i = map♯ (λ { (u , v , (h1 , h2 , h3)) →
        let γ = v ∷ u ∷ i ∷ B ∷ n ∷ y ∷ s ∷ [] in
        u , ∣ v , ( subst ⟨_⟩♯ (sym (appAt-adequate i6 i2 i1 γ)) h1
                  , subst ⟨_⟩♯ (sym (appAt-adequate i5 i2 i0 γ)) h2
                  , subst ⟨_⟩♯ (sym (appC-adequate E i1 i0 γ)) h3 ) ∣♯ })
```

```agda
      bodyOut : (y s n b : S)
              → ⟨ (n ∷ y ∷ s ∷ []) ⊨ domAt i2 i0 ⟩♯
              → b .fst ≡ B .fst
              → ⟨ (b ∷ n ∷ y ∷ s ∷ []) ⊨ envOverAt i2 i1 i0 ⟩♯
              → ⟨ (b ∷ n ∷ y ∷ s ∷ []) ⊨ ∀̇∈ (var i1) entFo ⟩♯
              → Wit y s
      bodyOut y s n b hd eb he hS =
        ∣ n , ( hd
              , envOverAt-transport (b ∷ n ∷ y ∷ s ∷ []) (B ∷ n ∷ y ∷ s ∷ [])
                  i2 i1 i0 i2 i1 i0 refl refl eb he
              , λ i i∈n → entOut y s n b i (hS i i∈n) ) ∣♯

    fo-out : (y s : S) → ⟨ (y ∷ s ∷ []) ⊨ fo ⟩♯ → Wit y s
    fo-out y s h = bind♯ h (λ { (n , (hd , hb)) →
      bind♯ hb (λ { (b , (eb , (he , hS))) → bodyOut y s n b hd eb he hS }) })

    fo-in : (y s : S) → Wit y s → ⟨ (y ∷ s ∷ []) ⊨ fo ⟩♯
    fo-in y s = recΩ ((y ∷ s ∷ []) ⊨ fo)
      (λ { (n , (hd , he , hS)) →
        ∣ n , ( hd , ∣ B , ( refl , he , λ i i∈n → entIn y s n i (hS i i∈n) ) ∣♯ ) ∣♯ })
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module AtSeq (N : ℕ) (g : Ix A N) (s : S) (e : s .fst ≡ (envS A g) .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
    y₀ : S
    y₀ = envS B (fg g)

    private
      at : {k : ℕ} (h : Fin k → V♯) (j : Fin k)
         → pr (# (toℕ j)) (h j) ∈ᵗ env h
      at h j = subst ⟨_⟩♯ (sym (lookup-spec h j (h j))) refl

    wit : Wit y₀ s
    wit = ∣ nn N , ( hd , he , step ) ∣♯
      where
      hd : ⟨ (nn N ∷ y₀ ∷ s ∷ []) ⊨ domAt i2 i0 ⟩♯
      hd = domAt-fill i2 i0 (nn N ∷ y₀ ∷ s ∷ []) N (vA g) (isLA g) e refl

      he : ⟨ (B ∷ nn N ∷ y₀ ∷ s ∷ []) ⊨ envOverAt i2 i1 i0 ⟩♯
      he = envOverAt-transport (B ∷ nn N ∷ y₀ ∷ []) (B ∷ nn N ∷ y₀ ∷ s ∷ [])
             i2 i1 i0 i2 i1 i0 refl refl refl (envOver B (fg g))

      step : (i : S) → i .fst ∈ᵗ # N → Ent y₀ s i
      step i i∈N = map♯ atIndex (∈#-elim N (i .fst) i∈N)
        where
        atIndex : Σ[ k ∶ ℕ ] ((k < N) × (i .fst ≡ # k))
                → Σ[ u ∶ S ] Σ[ v ∶ S ]
                    ( pr (i .fst) (u .fst) ∈ᵗ s .fst
                    × pr (i .fst) (v .fst) ∈ᵗ y₀ .fst
                    × pr (u .fst) (v .fst) ∈ᵗ E .fst )
        atIndex (k , p , ei) =
            (vA g j , isLA g j) , (vB (fg g) j , isLB (fg g) j)
          , ( subst2 (λ a w → pr a (vA g j) ∈ᵗ w) (sym qi) (sym e) (at (vA g) j)
            , subst (λ a → pr a (vB (fg g) j) ∈ᵗ y₀ .fst) (sym qi) (at (vB (fg g)) j)
            , f-graph (g j) )
          where
          j : Fin N
          j = fromℕ' N k p
          qi : i .fst ≡ # (toℕ j)
          qi = ei ∙ cong #_ (sym (toFromId' N k p))
```

```agda
    only : (y : S) → Wit y s → y .fst ≡ y₀ .fst
    only y = recPath (λ { (n , (hd , he , hS)) → Only.final n hd he hS })
      where
      module Only (n : S)
                  (hd : ⟨ (n ∷ y ∷ s ∷ []) ⊨ domAt i2 i0 ⟩♯)
                  (he : ⟨ (B ∷ n ∷ y ∷ s ∷ []) ⊨ envOverAt i2 i1 i0 ⟩♯)
                  (hS : (i : S) → i .fst ∈ᵗ n .fst → Ent y s i) where
        qn : n .fst ≡ # N
        qn = domAt-numeral i2 i0 (n ∷ y ∷ s ∷ []) N (vA g) (isLA g) e hd

        opaque
          gR : Ix B N
          gR = Recover.g B N (B ∷ n ∷ y ∷ s ∷ []) i2 i1 i0 qn refl he

          gR-eq : y .fst ≡ (envS B gR) .fst
          gR-eq = Recover.recovers B N (B ∷ n ∷ y ∷ s ∷ []) i2 i1 i0 qn refl he

        pt : (j : Fin N) → gR j ≡ fg g j
        pt j = ↪-inj {v = B .fst} (recPath read (hS (nn (toℕ j)) j∈n))
          where
          j∈n : # (toℕ j) ∈ᵗ n .fst
          j∈n = subst (λ w → # (toℕ j) ∈ᵗ w) (sym qn) (#mono (toℕ j) N (toℕ<n j))

          read : Σ[ u ∶ S ] Σ[ v ∶ S ]
                   ( pr (# (toℕ j)) (u .fst) ∈ᵗ s .fst
                   × pr (# (toℕ j)) (v .fst) ∈ᵗ y .fst
                   × pr (u .fst) (v .fst) ∈ᵗ E .fst )
               → vB gR j ≡ vB (fg g) j
          read (u , v , (hu , hv , hE)) = sym qv ∙ qv'
            where
            qu : u .fst ≡ vA g j
            qu = subst ⟨_⟩♯ (lookup-spec (vA g) j (u .fst))
                   (subst (λ w → pr (# (toℕ j)) (u .fst) ∈ᵗ w) e hu)
            qv : v .fst ≡ vB gR j
            qv = subst ⟨_⟩♯ (lookup-spec (vB gR) j (v .fst))
                   (subst (λ w → pr (# (toℕ j)) (v .fst) ∈ᵗ w) gR-eq hv)
            qv' : v .fst ≡ vB (fg g) j
            qv' = svAt-out zero (E ∷ A ∷ []) sv u v (vB (fg g) j , isLB (fg g) j) hE
                    (subst (λ w → pr w (vB (fg g) j) ∈ᵗ E .fst) (sym qu) (f-graph (g j)))

        final : y .fst ≡ y₀ .fst
        final = gR-eq ∙ λ i → (envS B (funExt pt i)) .fst
```

</div>
</details>

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem s = s .fst ∈ᵗ (seqL A) .fst

  Rep : S → Type (ℓ-suc ℓ)
  Rep s = ∥ Σ[ n ∶ ℕ ] Σ[ g ∶ Ix A n ] (s .fst ≡ (envS A g) .fst) ∥♯[ ℓ ]

  rep : (s : S) → Mem s → Rep s
  rep s m = bind♯ (seqL-out A s m) (λ t →
    map♯ (λ { (g , e) → t .fst , g , e }) (envSet-out A (t .fst) s (t .snd)))
```

```agda
  R : Recursion
  R = record
    { dom   = seqL A
    ; graph = fo
    ; funct = λ s m → mereFunct fo s (map♯ (λ { (n , g , e) →
        AtSeq.y₀ n g s e
        , ( fo-in (AtSeq.y₀ n g s e) s (AtSeq.wit n g s e)
          , λ y' h → Σ≡Prop (λ v → (isL v) .snd) (AtSeq.only n g s e y' (fo-out y' s h)) ) })
        (rep s m)) }

  module T = Of R using ( funct; val; val-uniq )

  fn : (s : S) → Mem s → S
  fn = T.val

  fn-code : (s : S) (m : Mem s) (n : ℕ) (g : Ix A n) (e : s .fst ≡ (envS A g) .fst)
          → fn s m ≡ AtSeq.y₀ n g s e
  fn-code s m n g e =
    T.val-uniq s m (AtSeq.y₀ n g s e) (fo-in (AtSeq.y₀ n g s e) s (AtSeq.wit n g s e))

  into : (s : S) (m : Mem s) → (fn s m) .fst ∈ᵗ (seqL B) .fst
  into s m = recΩ ((fn s m) .fst ∈ (seqL B) .fst)
    (λ { (n , g , e) → subst (λ w → w .fst ∈ᵗ (seqL B) .fst) (sym (fn-code s m n g e))
           (seqL-in B n (envS B (fg g)) (envSet-in B (fg g))) })
    (rep s m)
```

```agda
  D : DefinableMap
  D = record
    { dom = seqL A ; cod = seqL B ; fn = fn ; into = into ; graph = fo
    ; defines = λ s m → T.funct s m .fst .snd
    ; only    = λ s m y h → sym (T.val-uniq s m y h) }

  private
    same : (n : ℕ) (g : Ix A n) (n' : ℕ) (g' : Ix A n')
         → (envS B (fg g)) .fst ≡ (envS B (fg g')) .fst
         → (envS A g) .fst ≡ (envS A g') .fst
    same n g n' g' q =
      subst P (env-len (envS B (fg g)) (vB (fg g)) (vB (fg g')) (isLB (fg g)) (isLB (fg g')) refl q)
        base g' q
      where
      P : ℕ → Type (ℓ-suc ℓ)
      P k = (h : Ix A k) → (envS B (fg g)) .fst ≡ (envS B (fg h)) .fst
          → (envS A g) .fst ≡ (envS A h) .fst
      base : P n
      base h q' = λ i → (envS A (funExt (λ j →
        f-inj (g j) (h j) (↪-inj {v = B .fst} (env-pt (vB (fg g)) (vB (fg h)) q' j))) i)) .fst

  inj : (s : S) (m : Mem s) (s' : S) (m' : Mem s')
      → (fn s m) .fst ≡ (fn s' m') .fst → s .fst ≡ s' .fst
  inj s m s' m' q = recPath (λ t → recPath (λ t' → go t t') (rep s' m')) (rep s m)
    where
    go : (t : Σ[ n ∶ ℕ ] Σ[ g ∶ Ix A n ] (s .fst ≡ (envS A g) .fst))
         (t' : Σ[ n ∶ ℕ ] Σ[ g ∶ Ix A n ] (s' .fst ≡ (envS A g) .fst))
       → s .fst ≡ s' .fst
    go (n , g , e) (n' , g' , e') =
        e
      ∙ same n g n' g'
          (sym (cong (λ p → p .fst) (fn-code s m n g e)) ∙ q ∙ cong (λ p → p .fst) (fn-code s' m' n' g' e'))
      ∙ sym e'

  injL : InjL (seqL A) (seqL B)
  injL = Inj.injL D inj
```

</div>
</details>

```agda
seq-map : (A B E : S) → InjCode E A B → InjL (seqL A) (seqL B)
seq-map A B E (sv , dm , ij , ran) = SeqMap.injL A B E sv dm ij ran
```

```agda
pinAt : ∀ {n} → S → Formula S (suc n) → Formula S n
pinAt c φ = ∃̇ ((var zero ≐ con c) ∧̇ φ)

pin-in : ∀ {n} (c : S) (φ : Formula S (suc n)) (γ : Vec S n)
       → ⟨ (c ∷ γ) ⊨ φ ⟩♯ → ⟨ γ ⊨ pinAt c φ ⟩♯
pin-in c φ γ h = ∣ c , (refl , h) ∣♯

pin-out : ∀ {n} (c : S) (φ : Formula S (suc n)) (γ : Vec S n)
        → ⟨ γ ⊨ pinAt c φ ⟩♯ → ⟨ (c ∷ γ) ⊨ φ ⟩♯
pin-out c φ γ = recΩ ((c ∷ γ) ⊨ φ)
  (λ { (z , (ez , h)) → subst (λ v → ⟨ (v ∷ γ) ⊨ φ ⟩♯) (Σ≡Prop (λ v → (isL v) .snd) ez) h })
```

```agda
isPropInjCode : (F a b : S) → isProp (InjCode F a b)
isPropInjCode F a b =
  isProp× (((F ∷ a ∷ []) ⊨ svAt zero) .fst .snd)
    (isProp× (((F ∷ a ∷ []) ⊨ domAt zero (suc zero)) .fst .snd)
      (isProp× (((F ∷ a ∷ []) ⊨ injAt zero) .fst .snd)
        (isPropΠ3 (λ _ y _ → (y .fst ∈ b .fst) .fst .snd))))

injcode-resp : (F F' a a' b : S) → F .fst ≡ F' .fst → a .fst ≡ a' .fst
             → InjCode F a b → InjCode F' a' b
injcode-resp F F' a a' b qF qa = subst2 {x = F} {y = F'} {z = a} {w = a'}
  (λ E A → InjCode E A b)
  (Σ≡Prop (λ v → (isL v) .snd) qF) (Σ≡Prop (λ v → (isL v) .snd) qa)
```

```agda
injFo : ∀ {n} → S → Fin n → Fin n → Formula S n
injFo b f B = svAt f ∧̇ domAt f B ∧̇ injAt f
            ∧̇ ∀̇ (∀̇ (appAt (suc (suc f)) i1 i0 ⇒̇ (var i0 ∈̇ con b)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module InjFo {n : ℕ} (b : S) (f B : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    F A : S
    F = lookup f γ
    A = lookup B γ

  read : ⟨ γ ⊨ injFo b f B ⟩♯ → InjCode F A b
  read (sv , dm , ij , ran) =
      svAt-in zero (F ∷ A ∷ []) (λ x y y' p q → svAt-out f γ sv x y y' p q)
    , domAt-intro zero (suc zero) (F ∷ A ∷ []) (λ x →
          (λ h → recΩ (x .fst ∈ A .fst)
                   (λ { (y , p) → domAt-out f B γ dm x y p }) h)
        , (λ hx → domAt-in f B γ dm x hx))
    , injAt-in zero (F ∷ A ∷ []) (λ y x x' p q → injAt-out f γ ij y x x' p q)
    , λ x y p → ran x y (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc f)) i1 i0 (y ∷ x ∷ γ))) p)

  fill : InjCode F A b → ⟨ γ ⊨ injFo b f B ⟩♯
  fill (sv , dm , ij , ran) =
      svAt-in f γ (λ x y y' p q → svAt-out zero (F ∷ A ∷ []) sv x y y' p q)
    , domAt-intro f B γ (λ x →
          (λ h → recΩ (x .fst ∈ A .fst)
                   (λ { (y , p) → domAt-out zero (suc zero) (F ∷ A ∷ []) dm x y p }) h)
        , (λ hx → domAt-in zero (suc zero) (F ∷ A ∷ []) dm x hx))
    , injAt-in f γ (λ y x x' p q → injAt-out zero (F ∷ A ∷ []) ij y x x' p q)
    , λ x y p → ran x y (subst ⟨_⟩♯ (appAt-adequate (suc (suc f)) i1 i0 (y ∷ x ∷ γ)) p)
```

</div>
</details>

```agda
Lω : S
Lω = LsetS ω ω-ord

LimitStageCounted : Type (ℓ-suc ℓ)
LimitStageCounted = InjL Lω ωʟ

move : (a a' b b' : S) → a .fst ≡ a' .fst → b .fst ≡ b' .fst → InjL a b → InjL a' b'
move a a' b b' qa qb h =
  injl-trans a' a b' (inclusion-coded a' a (λ z hz → subst (λ w → z ∈ᵗ w) (sym qa) hz))
    (injl-trans a b b' h (inclusion-coded b b' (λ z hz → subst (λ w → z ∈ᵗ w) qb hz)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module FinNo (n : ℕ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  t : Tally (finiteStage n)
  t = StageOrder.tally (stageOrder n)

  open Tally t using ( size; item; onto )

  N : ℕ
  N = suc size

  hOf : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫) → FB.Fin N → ⟪ Lset (# n) ⟫
  hOf f i = f (numeral-into-ω N (fromFin N i))

  Named : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫) → (k : ℕ) → k < N → Type (ℓ-suc ℓ)
  Named f k p = Σ[ j ∶ Fin size ] (item j ≡ ⟪ Lset (# n) ⟫↪ (hOf f (k , p)))

  named♯ : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫) (k : ℕ) (p : k < N) → ∥ Named f k p ∥♯[ ℓ ]
  named♯ f k p = onto (⟪ Lset (# n) ⟫↪ (hOf f (k , p))) (member (Lset (# n)) (hOf f (k , p)))

  squeeze : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫)
          → ((k : ℕ) (p : k < N) → Named f k p) → FB.Fin N → FB.Fin size
  squeeze f c i = toℕ (c (i .fst) (i .snd) .fst) , toℕ<n (c (i .fst) (i .snd) .fst)

  squeeze-inj : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫)
              → ((x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y)
              → (c : (k : ℕ) (p : k < N) → Named f k p) (x y : FB.Fin N)
              → squeeze f c x ≡ squeeze f c y → x ≡ y
  squeeze-inj f finj c x y e = fromFin-inj N x y (numeral-into-ω-inj N _ _ (finj _ _ (↪-inj {v = Lset (# n)} hxy)))
    where
    jeq : c (x .fst) (x .snd) .fst ≡ c (y .fst) (y .snd) .fst
    jeq = inj-toℕ (cong (λ p → p .fst) e)
    hxy : ⟪ Lset (# n) ⟫↪ (hOf f x) ≡ ⟪ Lset (# n) ⟫↪ (hOf f y)
    hxy = sym (c (x .fst) (x .snd) .snd) ∙ cong item jeq ∙ c (y .fst) (y .snd) .snd

  noinj : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫)
        → ((x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y) → ⊥₀
  noinj f finj = absurd♯ (λ c → no-inj-Fin size (squeeze f c) (squeeze-inj f finj c))
    (finChoice N (Named f) (named♯ f))
```

</div>
</details>

```agda
private
  NoInto : V♯ → Type ℓ
  NoInto w = (f : ⟪ ω ⟫ → ⟪ Lset w ⟫)
           → ((x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y) → ⊥₀

  NoIntoₚ : (w : V♯) → hProp ℓ
  NoIntoₚ w = NoInto w , isPropΠ λ _ → isPropΠ λ _ → isProp⊥

  nullNoInto : (w : V♯) → isNull ℓ (NoIntoₚ w)
  nullNoInto w P d h f finj = d (λ p → h p f finj)

  no-inj-fin : (g : V♯) → g ∈ᵗ ω → NoInto g
  no-inj-fin g g∈ω = rec♯ (NoIntoₚ g) (nullNoInto g)
    (λ { (k , e) → subst NoInto (sym e) (FinNo.noinj k) })
    (FiniteBase.ω-mem→numeral g g∈ω)
```

```agda
hω : ⟨ isL ω ⟩
hω = isL-ord ω ω-ord

Rω : S
Rω = relL ω hω ω-ord

specω : IsRel ω Rω
specω = relL-spec ω hω ω-ord

Rsub : (y x : S) → Holds Rω y x
     → (y .fst ∈ᵗ Lset ω) × (x .fst ∈ᵗ Lset ω)
Rsub y x h = related-elim ω (pr (y .fst) (x .fst))
  ((y .fst ∈ Lset ω) ∧̃ (x .fst ∈ Lset ω))
  (λ o a b q _ → subst (λ w → w ∈ᵗ Lset ω) (sym (pr-inj q .fst)) (a .snd)
               , subst (λ w → w ∈ᵗ Lset ω) (sym (pr-inj q .snd)) (b .snd))
  rel
  where
  rel : ⟨ Related ω (pr (y .fst) (x .fst)) ⟩♯
  rel = subst (λ w → ⟨ Related ω w ⟩♯) (prʟ-fst y x)
    (specω (prʟ y x) .fst
      (subst (λ w → w ∈ᵗ Rω .fst) (sym (prʟ-fst y x)) h))

module OT = Code Lω Rω Rsub using ( module Conjuncts; Dom; _≺_; isProp≺; ≺-in; ≺-out; null≺ )

Wω : SWO♯ ⟪ Lset ω ⟫
Wω = carry (Lset ω) (orderAt ω ω-ord)

open SWO♯ Wω using () renaming ( _<∙_ to _<ω_ )

≺→< : (a b : OT.Dom) → a OT.≺ b → a <ω b
≺→< a b k = ixRel-rep ω ω-ord Rω specω a b (OT.≺-out a b k)

<→≺ : (a b : OT.Dom) → a <ω b → a OT.≺ b
<→≺ a b k = OT.≺-in a b (ixRel-fill ω ω-ord Rω specω a b k)

private module WD = Sheafified OT._≺_ ℓ
```

`-- perf:` `wfω` transfers the well-founded order along `≺→<`; it is sealed with the order laws, as `Coll.wf` is.

```agda
opaque
  wfω : WD.WellFounded♯
  wfω = Sheafified.induction _<ω_ ℓ (SWO♯.wf∙ Wω) Z nZ step
    where
    Z : OT.Dom → hProp (ℓ-suc ℓ)
    Z n = WD.Acc♯ n , WD.isPropAcc♯

    nZ : (n : OT.Dom) → isNull ℓ (Z n)
    nZ n = WD.isNullAcc♯ n

    step : (n : OT.Dom) → ((m : OT.Dom) → m <ω n → ⟨ Z m ⟩) → ⟨ Z n ⟩
    step n ih = WD.acc (λ n' k → ih n' (≺→< n' n k))

  transω : {a b c : OT.Dom} → a OT.≺ b → b OT.≺ c → a OT.≺ c
  transω {a} {b} {c} k k' =
    <→≺ a c (SWO♯.trans∙ Wω a b c (≺→< a b k) (≺→< b c k'))

  triω : (a b : OT.Dom) → ∥ (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a)) ∥♯[ ℓ ]
  triω a b = map♯ go (SWO♯.tri∙ Wω a b)
    where
    go : TriW (a <ω b) (a ≡ b) (b <ω a)
       → (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a))
    go (lt h) = inl (<→≺ a b h)
    go (eq e) = inr (inl e)
    go (gt h) = inr (inr (<→≺ b a h))
```

```agda
module C = OT.Conjuncts wfω transω using ( module Inj; col; col-ord; col-out; colTable; otL; otL-out )
module I = C.Inj triω using ( code; col-inj )
```

```agda
private module F = Family ω (λ δ _ → orderData δ) ω-ord using ( Before; famRel; bornAt )

private
  unfoldω : (a b : MemOf (Lset ω))
          → relOf (orderAt ω ω-ord) a b ≡ ⟨ F.famRel a b ⟩♯
  unfoldω a b = cong (λ z → ⟨ (z ω-ord) .fst a b ⟩♯) (orderData-step ω)
    ∙ cong (λ R → ⟨ R a b ⟩♯) (famStep-rel ω (λ δ _ → orderData δ) ω-ord)

  bAt : MemOf (Lset ω) → V♯
  bAt a = F.bornAt a .fst

  bAt∈ω : (a : MemOf (Lset ω)) → bAt a ∈ᵗ ω
  bAt∈ω a = F.bornAt a .snd

  bAt-ord : (a : MemOf (Lset ω)) → IsOrd (bAt a)
  bAt-ord a = mem-ord {A = ω} ω-ord (bAt a) (bAt∈ω a)

  self-at : (a : MemOf (Lset ω)) → a .fst ∈ᵗ Lset (sucV (bAt a))
  self-at a = birth-mem (a .fst) (Lset→isL ω ω-ord (a .fst) (a .snd))
```

```agda
  step-bound : (a b : MemOf (Lset ω)) → ⟨ F.famRel a b ⟩♯
             → a .fst ∈ᵗ Lset (sucV (bAt b))
  step-bound a b = recΩ {X = F.Before a b} (a .fst ∈ Lset (sucV (bAt b))) go
    where
    go : F.Before a b → a .fst ∈ᵗ Lset (sucV (bAt b))
    go (inl h) = recΩ (a .fst ∈ Lset (sucV (bAt b))) raise
      (suc∈or≡ (bAt a) (bAt b) (bAt-ord a) (bAt-ord b) h)
      where
      raise : (sucV (bAt a) ∈ᵗ bAt b) ⊎ (sucV (bAt a) ≡ bAt b)
            → a .fst ∈ᵗ Lset (sucV (bAt b))
      raise (inl k) = Lset-mono {α = sucV (bAt b)} {β = sucV (bAt a)}
        (∈sucV-inl {x = bAt b} {z = sucV (bAt a)} k) (self-at a)
      raise (inr e) = Lset-mono {α = sucV (bAt b)} {β = sucV (bAt a)}
        (subst (λ w → sucV (bAt a) ∈ᵗ sucV w) e (self∈sucV (sucV (bAt a))))
        (self-at a)
    go (inr (e , u)) =
      subst (λ w → a .fst ∈ᵗ Lset (sucV w)) (sym e) (u .fst)
```

```agda
  atIx : OT.Dom → MemOf (Lset ω)
  atIx m = ⟪ Lset ω ⟫↪ m , member (Lset ω) m

  gOf : OT.Dom → V♯
  gOf p = sucV (bAt (atIx p))

  gOf∈ω : (p : OT.Dom) → gOf p ∈ᵗ ω
  gOf∈ω p = ω-limit (bAt (atIx p)) (bAt∈ω (atIx p))

  seg-bound : (p r : OT.Dom) → r OT.≺ p
            → ⟪ Lset ω ⟫↪ r ∈ᵗ Lset (gOf p)
  seg-bound p r k =
    step-bound (atIx r) (atIx p) (transport (unfoldω (atIx r) (atIx p)) (≺→< r p k))
```

```agda
  SegP : OT.Dom → V♯ → OT.Dom → hProp (ℓ-suc ℓ)
  SegP p b r = ((r OT.≺ p) × (C.col r ≡ b))
             , isProp× (OT.isProp≺ r p) (trunc (C.col r) b)

  nullSeg : (p : OT.Dom) (b : V♯) (r : OT.Dom) → isNull ℓ (SegP p b r)
  nullSeg p b r = null∧ ℓ ((r OT.≺ p) , OT.isProp≺ r p) ((C.col r ≡ b) , trunc (C.col r) b)
    (OT.null≺ r p) (nullPath (C.col r) b)

  uniqSeg : (p : OT.Dom) (b : V♯) (r r' : OT.Dom) → ⟨ SegP p b r ⟩ → ⟨ SegP p b r' ⟩ → r ≡ r'
  uniqSeg p b r r' (_ , e) (_ , e') = I.col-inj r r' (e ∙ sym e')

  opaque
    seg : (p : OT.Dom) (b : V♯) → b ∈ᵗ C.col p → Σ[ r ∶ OT.Dom ] ⟨ SegP p b r ⟩
    seg p b h = extract⟪⟫ (Lset ω) (SegP p b) (nullSeg p b) (uniqSeg p b) (C.col-out p b h)
```

```agda
col-fin : (p : OT.Dom) → C.col p ∈ᵗ ω
col-fin p = recΩ (C.col p ∈ ω) go (ord-tri (C.col p) (C.col-ord p) ω ω-ord)
  where
  refute : ((z : V♯) → z ∈ᵗ ω → z ∈ᵗ C.col p) → ⊥₀
  refute sub = no-inj-fin (gOf p) (gOf∈ω p) f f-inj
    where
    s : (x : ⟪ ω ⟫) → Σ[ r ∶ OT.Dom ] ⟨ SegP p (⟪ ω ⟫↪ x) r ⟩
    s x = seg p (⟪ ω ⟫↪ x) (sub (⟪ ω ⟫↪ x) (member ω x))
    fb : (x : ⟪ ω ⟫)
       → Σ[ m ∶ ⟪ Lset (gOf p) ⟫ ] (⟪ Lset (gOf p) ⟫↪ m ≡ ⟪ Lset ω ⟫↪ (s x .fst))
    fb x = ∈-asFiber {v = Lset (gOf p)} (seg-bound p (s x .fst) (s x .snd .fst))
    f : ⟪ ω ⟫ → ⟪ Lset (gOf p) ⟫
    f x = fb x .fst
    f-inj : (x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y
    f-inj x y e = ↪-inj {v = ω}
      (sym (s x .snd .snd) ∙ cong C.col rr ∙ s y .snd .snd)
      where
      rr : s x .fst ≡ s y .fst
      rr = ↪-inj {v = Lset ω}
        (sym (fb x .snd) ∙ cong ⟪ Lset (gOf p) ⟫↪ e ∙ fb y .snd)

  go : (C.col p ∈ᵗ ω) ⊎ ((C.col p ≡ ω) ⊎ (ω ∈ᵗ C.col p)) → C.col p ∈ᵗ ω
  go (inl k) = k
  go (inr (inl e)) =
    ⊥₀-rec (refute (λ z z∈ω → subst (λ w → z ∈ᵗ w) (sym e) z∈ω))
  go (inr (inr ω∈c)) =
    ⊥₀-rec (refute (λ z z∈ω → C.col-ord p .fst z∈ω ω∈c))

otL⊆ω : (z : V♯) → z ∈ᵗ C.otL .fst → z ∈ᵗ ω
otL⊆ω z h = recΩ (z ∈ ω)
  (λ { (b , e) → subst (λ w → w ∈ᵗ ω) e (col-fin b) })
  (C.otL-out z h)

limit-stage-counted : LimitStageCounted
limit-stage-counted =
  injl-trans Lω C.otL ωʟ ∣ C.colTable , I.code ∣♯
    (inclusion-coded C.otL ωʟ otL⊆ω)
```
