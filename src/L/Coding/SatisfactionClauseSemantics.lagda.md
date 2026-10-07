```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Semantics of the satisfaction clauses
<!--zh-->
# 满足子句的语义
<!--ja-->
# 充足の各節の意味論
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter reads each constructor clause of the satisfaction table as an exact extensional condition on a candidate value set, and proves a bridge for each constructor showing that the recursively defined set `Sat`{.Agda} meets that condition. These bridges turn the clauses into steps of the semantic recursion; they do not by themselves show that a whole table is a function. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把满足关系表的每条构造子子句读作对候选取值集的精确外延条件，并对每种构造子证明一条桥接引理，说明递归定义的集合 `Sat`{.Agda} 满足该条件。这些桥接引理把各条子句变成语义递归中的一步；它们本身并不说明整张表是一个函数。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、充足関係表の各構成子の節を、候補の値の集合に対する正確な外延的条件として読み、各構成子について、再帰的に定義された集合 `Sat`{.Agda} がその条件を満たすことを示す橋渡しを証明する。これらの橋渡しは節を意味論的再帰の一段階にするが、それだけでは表全体が関数であることは示されない。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.SatisfactionClauseSemantics {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; Term; var; con; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ⊤̇; ⊥̇; ∃̇_; ∀̇_; ∃̇∈; ∀̇∈ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; Path♯; nullPath )
open import V.Constructions {ℓ} Ωr using ( #_; sucV )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #-inj′ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.Environment {ℓ} Ωr using ( env; lookup-spec )
open import L.Coding.EnvironmentSet {ℓ} Ωr using ( envSet )
open import L.Coding.Model {ℓ} Ωr using ( prAtL; container )
open import L.Coding.Expressions {ℓ} Ωr using ( sucAtL; consAtL )
import L.Coding.Expressions {ℓ} Ωr as CodingExpressions
open import L.Axioms.Basic {ℓ} Ωr using ( extensionalL )
open import L.Coding.Quantification {ℓ} Ωr using
  ( i0; i1; i2; i3; i4; i5; i6; i8; i9; i11; i12; i14; i16; i17; i19; sh
  ; pr-out; pr-in; down; sndS; suc-out; suc-in
  ; sndEx; sndAll; bothEx
  ; sndEx-out; sndAll-in; bothEx-out; bothAll-in
  ; fillSnd; fillBoth; useSnd; useBoth )
open import L.Coding.CodeDomain {ℓ} Ωr using ( Tags )
open import L.Coding.CodeAlphabet {ℓ} Ωr using ( module Alphabet )
open import L.Coding.SatisfactionClauses {ℓ} Ωr
  using ( extB; fstAll; subAt; subSucAt; tmIs; module Rel; module Clause )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapTm )
open import L.Coding.Satisfaction {ℓ} Ωr using ( Sat; Sat-mem; cond )
open import L.Coding.SatisfactionBridge {ℓ} Ωr using ( asConst )
import L.Coding.SatisfactionBridge {ℓ} Ωr as Semantic
```

```agda
open import Cubical.Data.Nat using ( znots; snotz )

module E = CodingExpressions.PairExpression

open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  rec∥ : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy}
       → (X → ∥ Y ∥♯[ ℓ ]) → ∥ X ∥♯[ ℓ ] → ∥ Y ∥♯[ ℓ ]
  rec∥ f t = bind♯ t f

  PathΩ : V♯ → V♯ → Ω♯ ℓ
  PathΩ x y = Path♯ x y , nullPath x y
```

```agda
ExtFact : (y F : V♯) (P : S → Type (ℓ-suc ℓ)) → Type (ℓ-suc ℓ)
ExtFact y F P = ((z : S) → z .fst ∈ᵗ y → z .fst ∈ᵗ F × P z)
              × ((z : S) → z .fst ∈ᵗ F → P z → z .fst ∈ᵗ y)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (y F : Fin j) (φ : Formula S (1 + j)) (δ : Vec S j) where
```
</summary>
<div class="submodule-fold-content">

```agda
  extB-out : ⟨ δ ⊨ extB y F φ ⟩♯ → ExtFact ((lookup y δ) .fst) ((lookup F δ) .fst) (λ z → ⟨ (z ∷ δ) ⊨ φ ⟩♯)
  extB-out h = h
  extB-in : ExtFact ((lookup y δ) .fst) ((lookup F δ) .fst) (λ z → ⟨ (z ∷ δ) ⊨ φ ⟩♯) → ⟨ δ ⊨ extB y F φ ⟩♯
  extB-in h = h
```

</div>
</details>

```agda
ext-unique : (y y' F : S) (P : S → Type (ℓ-suc ℓ))
           → ExtFact (y .fst) (F .fst) P → ExtFact (y' .fst) (F .fst) P → y .fst ≡ y' .fst
ext-unique y y' F P (o1 , i1') (o2 , i2') =
  cong (λ p → p .fst) (extensionalL {a = y} {b = y'} (λ z → hProp♯≡
    (λ hz → i2' z (o1 z hz .fst) (o1 z hz .snd))
    (λ hz → i1' z (o2 z hz .fst) (o2 z hz .snd))))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (T ar a : Fin j) (body : Formula S (4 + j)) (δ : Vec S j) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Tv = (lookup T δ) .fst
    TS = lookup T δ
    A = (lookup ar δ) .fst
    Av = (lookup a δ) .fst
  subAt-out : ⟨ δ ⊨ subAt T ar a body ⟩♯ → (c₁ ya : S) (m : pr (c₁ .fst) (ya .fst) ∈ᵗ Tv)
            → c₁ .fst ≡ pr A Av
            → ⟨ (ya ∷ c₁ ∷ container (down TS (pr (c₁ .fst) (ya .fst)) m) c₁ ya refl .fst
                 ∷ down TS (pr (c₁ .fst) (ya .fst)) m ∷ δ) ⊨ body ⟩♯
  subAt-out h c₁ ya m e =
    useBoth i0 (down TS (pr (c₁ .fst) (ya .fst)) m ∷ δ) c₁ ya refl (prAtL i1 (sh 4 ar) (sh 4 a) ⇒̇ body)
      (h (down TS (pr (c₁ .fst) (ya .fst)) m) m)
      (pr-in i1 (sh 4 ar) (sh 4 a)
        (ya ∷ c₁ ∷ container (down TS (pr (c₁ .fst) (ya .fst)) m) c₁ ya refl .fst
           ∷ down TS (pr (c₁ .fst) (ya .fst)) m ∷ δ) e)
  subAt-in : ((c₁ ya s e' : S) → e' .fst ∈ᵗ Tv → e' .fst ≡ pr (c₁ .fst) (ya .fst) → c₁ .fst ≡ pr A Av
              → ⟨ (ya ∷ c₁ ∷ s ∷ e' ∷ δ) ⊨ body ⟩♯)
           → ⟨ δ ⊨ subAt T ar a body ⟩♯
  subAt-in g e' e'∈ = bothAll-in i0 (prAtL i1 (sh 4 ar) (sh 4 a) ⇒̇ body) (e' ∷ δ)
    (λ c₁ ya s s∈ c₁∈ ya∈ e hp → g c₁ ya s e' e'∈ e (pr-out i1 (sh 4 ar) (sh 4 a) (ya ∷ c₁ ∷ s ∷ e' ∷ δ) hp))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (T ar a : Fin j) (body : Formula S (6 + j)) (δ : Vec S j) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Tv = (lookup T δ) .fst
    TS = lookup T δ
    A = (lookup ar δ) .fst
    Av = (lookup a δ) .fst
  subSucAt-out : ⟨ δ ⊨ subSucAt T ar a body ⟩♯ → (c₁ ya ar' : S) (m : pr (c₁ .fst) (ya .fst) ∈ᵗ Tv)
               → (e : c₁ .fst ≡ pr (ar' .fst) Av) → ar' .fst ≡ sucV A
               → ⟨ (ar' ∷ container c₁ ar' (lookup a δ) e .fst ∷ ya ∷ c₁
                    ∷ container (down TS (pr (c₁ .fst) (ya .fst)) m) c₁ ya refl .fst
                    ∷ down TS (pr (c₁ .fst) (ya .fst)) m ∷ δ) ⊨ body ⟩♯
  subSucAt-out h c₁ ya ar' m e es =
    (h4 (container c₁ ar' (lookup a δ) e .fst) (container c₁ ar' (lookup a δ) e .snd .fst)
        ar' (container c₁ ar' (lookup a δ) e .snd .snd .fst)
        (pr-in (sh 2 i1) i0 (sh 2 (sh 4 a)) δ6 e))
      (suc-in (sh 6 ar) i0 δ6 es)
    where
    e'S = down TS (pr (c₁ .fst) (ya .fst)) m
    δ4 : Vec S (4 + j)
    δ4 = ya ∷ c₁ ∷ container e'S c₁ ya refl .fst ∷ e'S ∷ δ
    δ6 : Vec S (6 + j)
    δ6 = ar' ∷ container c₁ ar' (lookup a δ) e .fst ∷ δ4
    h4 : ⟨ δ4 ⊨ fstAll i1 (sh 4 a) (sucAtL (sh 6 ar) i0 ⇒̇ body) ⟩♯
    h4 = useBoth i0 (e'S ∷ δ) c₁ ya refl (fstAll i1 (sh 4 a) (sucAtL (sh 6 ar) i0 ⇒̇ body)) (h e'S m)
  subSucAt-in : ((c₁ ya ar' s s' e' : S) → e' .fst ∈ᵗ Tv → e' .fst ≡ pr (c₁ .fst) (ya .fst)
                 → c₁ .fst ≡ pr (ar' .fst) Av → ar' .fst ≡ sucV A
                 → ⟨ (ar' ∷ s' ∷ ya ∷ c₁ ∷ s ∷ e' ∷ δ) ⊨ body ⟩♯)
              → ⟨ δ ⊨ subSucAt T ar a body ⟩♯
  subSucAt-in g e' e'∈ = bothAll-in i0 (fstAll i1 (sh 4 a) (sucAtL (sh 6 ar) i0 ⇒̇ body)) (e' ∷ δ)
    (λ c₁ ya s s∈ c₁∈ ya∈ e s' s'∈ ar' ar'∈ hp hs →
      g c₁ ya ar' s s' e' e'∈ e
        (pr-out (sh 2 i1) i0 (sh 2 (sh 4 a)) (ar' ∷ s' ∷ ya ∷ c₁ ∷ s ∷ e' ∷ δ) hp)
        (suc-out (sh 6 ar) i0 (ar' ∷ s' ∷ ya ∷ c₁ ∷ s ∷ e' ∷ δ) hs))
```

</div>
</details>

```agda
TmIsV : V♯ → V♯ → V♯ → Type (ℓ-suc ℓ)
TmIsV t z v = ∥ (t ≡ pr (# 0) v) ⊎ (Σ[ i ∶ V♯ ] ((t ≡ pr (# 1) i) × pr i v ∈ᵗ z)) ∥♯[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (t z v N0 N1 : Fin j) (δ : Vec S j)
  (q0 : (lookup N0 δ) .fst ≡ # 0) (q1 : (lookup N1 δ) .fst ≡ # 1) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Tv = (lookup t δ) .fst
    Z = (lookup z δ) .fst
    Vv = (lookup v δ) .fst
    N1v = (lookup N1 δ) .fst
    inner : Formula S (2 + j)
    inner = ∃̇∈ (var (sh 2 z)) (prAtL i0 i1 (sh 3 v))
    Inner : (i s : S) → Type (ℓ-suc ℓ)
    Inner i s = ∥ Σ[ q ∶ S ] (q .fst ∈ᵗ Z × ⟨ (q ∷ i ∷ s ∷ δ) ⊨ prAtL i0 i1 (sh 3 v) ⟩♯) ∥♯[ ℓ ]
    Outer : Type (ℓ-suc ℓ)
    Outer = ∥ Σ[ i ∶ S ] Σ[ s ∶ S ] ((Tv ≡ pr N1v (i .fst)) × ⟨ (i ∷ s ∷ δ) ⊨ inner ⟩♯) ∥♯[ ℓ ]
    viaQ : (i s : S) → Tv ≡ pr N1v (i .fst) → Inner i s → TmIsV Tv Z Vv
    viaQ i s e = map♯
      (λ { (q , (q∈ , hp)) → inr (i .fst , ( e ∙ cong (λ a → pr a (i .fst)) q1
         , subst (λ u → u ∈ᵗ Z) (pr-out i0 i1 (sh 3 v) (q ∷ i ∷ s ∷ δ) hp) q∈ )) })
    viaI : Outer → TmIsV Tv Z Vv
    viaI = rec∥ (λ { (i , s , (e , hq)) → viaQ i s e hq })
    cases : ⟨ δ ⊨ prAtL t N0 v ⟩♯ ⊎ ⟨ δ ⊨ sndEx t N1 inner ⟩♯ → TmIsV Tv Z Vv
    cases (inl h) = ∣ inl (pr-out t N0 v δ h ∙ cong (λ a → pr a Vv) q0) ∣♯
    cases (inr h) = viaI (sndEx-out t N1 inner δ h)
  tmIs-out : ⟨ δ ⊨ tmIs t z v N0 N1 ⟩♯ → TmIsV Tv Z Vv
  tmIs-out h = rec∥ cases h
  private
    build : (Tv ≡ pr (# 0) Vv) ⊎ (Σ[ i ∶ V♯ ] ((Tv ≡ pr (# 1) i) × pr i Vv ∈ᵗ Z))
          → ⟨ δ ⊨ tmIs t z v N0 N1 ⟩♯
    build (inl e) = ∣ inl (pr-in t N0 v δ (e ∙ cong (λ a → pr a Vv) (sym q0))) ∣♯
    build (inr (i , (e , hp))) = ∣ inr (fillSnd t δ (lookup N1 δ) iS e' inner hq N1 refl) ∣♯
      where
      iS : S
      iS = sndS (lookup t δ) (# 1) i e
      qS : S
      qS = down (lookup z δ) (pr i Vv) hp
      e' : Tv ≡ pr N1v (iS .fst)
      e' = e ∙ cong (λ a → pr a i) (sym q1)
      δ3 : Vec S (3 + j)
      δ3 = qS ∷ iS ∷ container (lookup t δ) (lookup N1 δ) iS e' .fst ∷ δ
      hq : ⟨ (iS ∷ container (lookup t δ) (lookup N1 δ) iS e' .fst ∷ δ) ⊨ inner ⟩♯
      hq = ∣ qS , (hp , pr-in i0 i1 (sh 3 v) δ3 refl) ∣♯
  tmIs-in : TmIsV Tv Z Vv → ⟨ δ ⊨ tmIs t z v N0 N1 ⟩♯
  tmIs-in = recΩ (δ ⊨ tmIs t z v N0 N1) build
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Frame {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Tv = (lookup T γ) .fst
    Cv = (lookup C γ) .fst
    Ev = (lookup E γ) .fst
    module Cl = Clause T w C E N
    module R = Rel T w N
    inner9 : Fin 10 → Formula S (9 + m)
    inner9 k = ∀̇∈ (var (sh 9 T)) (sndAll i0 i5 (R.relN (toℕ k)))
    inner7 : Fin 10 → Formula S (7 + m)
    inner7 k = sndAll i0 (sh 7 (N k)) (inner9 k)
    inner4 : Fin 10 → Formula S (4 + m)
    inner4 k = ∀̇∈ (var (sh 4 C)) (sndAll i0 i2 (inner7 k))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module At (ar F c p r yc : S) (q∈ : pr (ar .fst) (F .fst) ∈ᵗ Ev)
            (ec : c .fst ≡ pr (ar .fst) (p .fst)) (k : Fin 10)
            (ep : p .fst ≡ pr ((lookup (N k) γ) .fst) (r .fst))
            (e∈ : pr (c .fst) (yc .fst) ∈ᵗ Tv) where
```
</summary>
<div class="submodule-fold-content">

```agda
    qS eS : S
    qS = down (lookup E γ) (pr (ar .fst) (F .fst)) q∈
    eS = down (lookup T γ) (pr (c .fst) (yc .fst)) e∈
    δ4 : Vec S (4 + m)
    δ4 = F ∷ ar ∷ container qS ar F refl .fst ∷ qS ∷ γ
    δ7 : Vec S (7 + m)
    δ7 = p ∷ container c ar p ec .fst ∷ c ∷ δ4
    δ9 : Vec S (9 + m)
    δ9 = r ∷ container p (lookup (N k) γ) r ep .fst ∷ δ7
    δ12 : Vec S (12 + m)
    δ12 = yc ∷ container eS c yc refl .fst ∷ eS ∷ δ9
```

</div>
</details>

```agda
  clause-out : (k : Fin 10) → ⟨ γ ⊨ Cl.clause k ⟩♯
             → (ar F c p r yc : S) (q∈ : pr (ar .fst) (F .fst) ∈ᵗ Ev) → c .fst ∈ᵗ Cv
             → (ec : c .fst ≡ pr (ar .fst) (p .fst)) → (ep : p .fst ≡ pr (# (toℕ k)) (r .fst))
             → (e∈ : pr (c .fst) (yc .fst) ∈ᵗ Tv)
             → ⟨ At.δ12 ar F c p r yc q∈ ec k (ep ∙ cong (λ a → pr a (r .fst)) (sym (tg k))) e∈ ⊨ R.relN (toℕ k) ⟩♯
  clause-out k h ar F c p r yc q∈ c∈ ec ep e∈ =
    useSnd i0 (A.eS ∷ A.δ9) c yc refl (R.relN (toℕ k)) i5 refl (h9 A.eS e∈)
    where
    module A = At ar F c p r yc q∈ ec k (ep ∙ cong (λ a → pr a (r .fst)) (sym (tg k))) e∈
    h4 : ⟨ A.δ4 ⊨ inner4 k ⟩♯
    h4 = useBoth i0 (A.qS ∷ γ) ar F refl (inner4 k) (h A.qS q∈)
    h7 : ⟨ A.δ7 ⊨ inner7 k ⟩♯
    h7 = useSnd i0 (c ∷ A.δ4) ar p ec (inner7 k) i2 refl (h4 c c∈)
    h9 : ⟨ A.δ9 ⊨ inner9 k ⟩♯
    h9 = useSnd i0 A.δ7 (lookup (N k) γ) r (ep ∙ cong (λ a → pr a (r .fst)) (sym (tg k))) (inner9 k) (sh 7 (N k)) refl h7
  clause-in : (k : Fin 10)
            → ((q ar F s c p s1 r s2 e yc s3 : S) → q .fst ∈ᵗ Ev → q .fst ≡ pr (ar .fst) (F .fst)
               → c .fst ∈ᵗ Cv → c .fst ≡ pr (ar .fst) (p .fst) → p .fst ≡ pr (# (toℕ k)) (r .fst)
               → e .fst ∈ᵗ Tv → e .fst ≡ pr (c .fst) (yc .fst)
               → ⟨ (yc ∷ s3 ∷ e ∷ r ∷ s2 ∷ p ∷ s1 ∷ c ∷ F ∷ ar ∷ s ∷ q ∷ γ) ⊨ R.relN (toℕ k) ⟩♯)
            → ⟨ γ ⊨ Cl.clause k ⟩♯
  clause-in k g q q∈ = bothAll-in i0 (inner4 k) (q ∷ γ) (λ ar F s s∈ ar∈ F∈ eq c c∈ →
    sndAll-in i0 i2 (inner7 k) (c ∷ F ∷ ar ∷ s ∷ q ∷ γ) (λ p s1 s1∈ p∈ ec →
      sndAll-in i0 (sh 7 (N k)) (inner9 k) (p ∷ s1 ∷ c ∷ F ∷ ar ∷ s ∷ q ∷ γ) (λ r s2 s2∈ r∈ ep e e∈ →
        sndAll-in i0 i5 (R.relN (toℕ k)) (e ∷ r ∷ s2 ∷ p ∷ s1 ∷ c ∷ F ∷ ar ∷ s ∷ q ∷ γ) (λ yc s3 s3∈ yc∈ ee →
          g q ar F s c p s1 r s2 e yc s3 q∈ eq c∈ ec (ep ∙ cong (λ a → pr a (r .fst)) (tg k)) e∈ ee))))
  total-out : ⟨ γ ⊨ Cl.total ⟩♯ → (c : S) → c .fst ∈ᵗ Cv → ∥ Σ[ yc ∶ S ] pr (c .fst) (yc .fst) ∈ᵗ Tv ∥♯[ ℓ ]
  total-out h c c∈ = rec∥
    (λ { (e , (e∈ , hs)) → map♯
      (λ { (yc , s , (ee , _)) → yc , subst (λ u → u ∈ᵗ Tv) ee e∈ })
      (sndEx-out i0 i1 ⊤̇ (e ∷ c ∷ γ) hs) })
    (h c c∈)
  total-in : ((c : S) → c .fst ∈ᵗ Cv → ∥ Σ[ yc ∶ S ] pr (c .fst) (yc .fst) ∈ᵗ Tv ∥♯[ ℓ ]) → ⟨ γ ⊨ Cl.total ⟩♯
  total-in g c c∈ = map♯
    (λ { (yc , m) → down (lookup T γ) (pr (c .fst) (yc .fst)) m
       , ( m , fillSnd i0 (down (lookup T γ) (pr (c .fst) (yc .fst)) m ∷ c ∷ γ) c yc refl ⊤̇ (λ b → b) i1 refl ) })
    (g c c∈)
  onC-out : ⟨ γ ⊨ Cl.onC ⟩♯ → (e : S) → e .fst ∈ᵗ Tv
          → ∥ Σ[ c ∶ S ] Σ[ yc ∶ S ] ((e .fst ≡ pr (c .fst) (yc .fst)) × c .fst ∈ᵗ Cv) ∥♯[ ℓ ]
  onC-out h e e∈ = map♯ (λ { (c , yc , s , (ee , c∈)) → c , yc , (ee , c∈) })
    (bothEx-out i0 (var i1 ∈̇ var (sh 4 C)) (e ∷ γ) (h e e∈))
  onC-in : ((e : S) → e .fst ∈ᵗ Tv → ∥ Σ[ c ∶ S ] Σ[ yc ∶ S ] ((e .fst ≡ pr (c .fst) (yc .fst)) × c .fst ∈ᵗ Cv) ∥♯[ ℓ ])
         → ⟨ γ ⊨ Cl.onC ⟩♯
  onC-in g e e∈ = recΩ ((e ∷ γ) ⊨ bothEx i0 (var i1 ∈̇ var (sh 4 C)))
    (λ { (c , yc , (ee , c∈)) → fillBoth i0 (e ∷ γ) c yc ee (var i1 ∈̇ var (sh 4 C)) c∈ })
    (g e e∈)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module RelRead {m : ℕ} (T w : Fin m) (N : Fin 10 → Fin m) (δ : Vec S (12 + m)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private module R = Rel T w N
  private
    yc = lookup i0 δ
    r = lookup i3 δ
    F = lookup i8 δ
    ar = lookup i9 δ
    Tv = (lookup (sh 12 T) δ) .fst
    A = ar .fst
    Rv = r .fst
  Ext : ∀ {k} (env : Vec S k) (φ : Formula S (1 + k)) → Type (ℓ-suc ℓ)
  Ext env φ = ExtFact (yc .fst) (F .fst) (λ z → ⟨ (z ∷ env) ⊨ φ ⟩♯)
  bin-out : (op : ∀ {j} → Formula S j → Formula S j → Formula S j) → ⟨ δ ⊨ R.binRel op ⟩♯
          → (a b c₁ ya c₂ yb : S) → Rv ≡ pr (a .fst) (b .fst)
          → pr (c₁ .fst) (ya .fst) ∈ᵗ Tv → c₁ .fst ≡ pr A (a .fst)
          → pr (c₂ .fst) (yb .fst) ∈ᵗ Tv → c₂ .fst ≡ pr A (b .fst)
          → ∥ Σ[ s ∶ S ] Σ[ s₁ ∶ S ] Σ[ e₁ ∶ S ] Σ[ s₂ ∶ S ] Σ[ e₂ ∶ S ]
              Ext (yb ∷ c₂ ∷ s₂ ∷ e₂ ∷ ya ∷ c₁ ∷ s₁ ∷ e₁ ∷ b ∷ a ∷ s ∷ δ) (R.binBody op) ∥♯[ ℓ ]
  bin-out op h a b c₁ ya c₂ yb er m₁ e₁ m₂ e₂ =
    ∣ container r a b er .fst , container e₁S c₁ ya refl .fst , e₁S , container e₂S c₂ yb refl .fst , e₂S ,
      subAt-out (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op)) δ19
        (subAt-out (sh 15 T) i12 i1 (subAt (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op))) δ15
          (useBoth i3 δ a b er (subAt (sh 15 T) i12 i1 (subAt (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op)))) h)
          c₁ ya m₁ e₁)
        c₂ yb m₂ e₂ ∣♯
    where
    δ15 : Vec S (15 + m)
    δ15 = b ∷ a ∷ container r a b er .fst ∷ δ
    e₁S : S
    e₁S = down (lookup (sh 15 T) δ15) (pr (c₁ .fst) (ya .fst)) m₁
    δ19 : Vec S (19 + m)
    δ19 = ya ∷ c₁ ∷ container e₁S c₁ ya refl .fst ∷ e₁S ∷ δ15
    e₂S : S
    e₂S = down (lookup (sh 19 T) δ19) (pr (c₂ .fst) (yb .fst)) m₂
  bin-in : (op : ∀ {j} → Formula S j → Formula S j → Formula S j)
         → ((a b s c₁ ya s₁ e₁ c₂ yb s₂ e₂ : S) → Rv ≡ pr (a .fst) (b .fst)
            → e₁ .fst ∈ᵗ Tv → e₁ .fst ≡ pr (c₁ .fst) (ya .fst) → c₁ .fst ≡ pr A (a .fst)
            → e₂ .fst ∈ᵗ Tv → e₂ .fst ≡ pr (c₂ .fst) (yb .fst) → c₂ .fst ≡ pr A (b .fst)
            → Ext (yb ∷ c₂ ∷ s₂ ∷ e₂ ∷ ya ∷ c₁ ∷ s₁ ∷ e₁ ∷ b ∷ a ∷ s ∷ δ) (R.binBody op))
         → ⟨ δ ⊨ R.binRel op ⟩♯
  bin-in op g = bothAll-in i3 (subAt (sh 15 T) i12 i1 (subAt (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op)))) δ
    (λ a b s s∈ a∈ b∈ er →
      subAt-in (sh 15 T) i12 i1 (subAt (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op))) (b ∷ a ∷ s ∷ δ)
        (λ c₁ ya s₁ e₁ e₁∈ ee₁ e₁' →
          subAt-in (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op)) (ya ∷ c₁ ∷ s₁ ∷ e₁ ∷ b ∷ a ∷ s ∷ δ)
            (λ c₂ yb s₂ e₂ e₂∈ ee₂ e₂' →
              g a b s c₁ ya s₁ e₁ c₂ yb s₂ e₂ er e₁∈ ee₁ e₁' e₂∈ ee₂ e₂')))
  qu-out : (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j) → ⟨ δ ⊨ R.quRel q ⟩♯
         → (c₁ ya ar' : S) → pr (c₁ .fst) (ya .fst) ∈ᵗ Tv → c₁ .fst ≡ pr (ar' .fst) Rv → ar' .fst ≡ sucV A
         → ∥ Σ[ s ∶ S ] Σ[ s' ∶ S ] Σ[ e' ∶ S ] Ext (ar' ∷ s' ∷ ya ∷ c₁ ∷ s ∷ e' ∷ δ) (R.quBody q) ∥♯[ ℓ ]
  qu-out q h c₁ ya ar' mem e es =
    ∣ container e'S c₁ ya refl .fst , container c₁ ar' r e .fst , e'S
    , subSucAt-out (sh 12 T) i9 i3 (extB i6 i14 (R.quBody q)) δ h c₁ ya ar' mem e es ∣♯
    where
    e'S : S
    e'S = down (lookup (sh 12 T) δ) (pr (c₁ .fst) (ya .fst)) mem
  qu-in : (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
        → ((c₁ ya ar' s s' e' : S) → e' .fst ∈ᵗ Tv → e' .fst ≡ pr (c₁ .fst) (ya .fst)
           → c₁ .fst ≡ pr (ar' .fst) Rv → ar' .fst ≡ sucV A
           → Ext (ar' ∷ s' ∷ ya ∷ c₁ ∷ s ∷ e' ∷ δ) (R.quBody q))
        → ⟨ δ ⊨ R.quRel q ⟩♯
  qu-in q g = subSucAt-in (sh 12 T) i9 i3 (extB i6 i14 (R.quBody q)) δ g
  bq-out : (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
         → (c : ∀ {j} → Formula S j → Formula S j → Formula S j) → ⟨ δ ⊨ R.bqRel q c ⟩♯
         → (t a c₁ ya ar' : S) → Rv ≡ pr (t .fst) (a .fst)
         → pr (c₁ .fst) (ya .fst) ∈ᵗ Tv → c₁ .fst ≡ pr (ar' .fst) (a .fst) → ar' .fst ≡ sucV A
         → ∥ Σ[ s ∶ S ] Σ[ s₁ ∶ S ] Σ[ s' ∶ S ] Σ[ e' ∶ S ]
             Ext (ar' ∷ s' ∷ ya ∷ c₁ ∷ s₁ ∷ e' ∷ a ∷ t ∷ s ∷ δ) (R.bqBody q c) ∥♯[ ℓ ]
  bq-out q c h t a c₁ ya ar' er mem e es =
    ∣ container r t a er .fst , container e'S c₁ ya refl .fst , container c₁ ar' a e .fst , e'S ,
      subSucAt-out (sh 15 T) i12 i0 (extB i9 i17 (R.bqBody q c)) δ15
        (useBoth i3 δ t a er (subSucAt (sh 15 T) i12 i0 (extB i9 i17 (R.bqBody q c))) h)
        c₁ ya ar' mem e es ∣♯
    where
    δ15 : Vec S (15 + m)
    δ15 = a ∷ t ∷ container r t a er .fst ∷ δ
    e'S : S
    e'S = down (lookup (sh 15 T) δ15) (pr (c₁ .fst) (ya .fst)) mem
  bq-in : (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
        → (c : ∀ {j} → Formula S j → Formula S j → Formula S j)
        → ((t a s c₁ ya ar' s₁ s' e' : S) → Rv ≡ pr (t .fst) (a .fst)
           → e' .fst ∈ᵗ Tv → e' .fst ≡ pr (c₁ .fst) (ya .fst)
           → c₁ .fst ≡ pr (ar' .fst) (a .fst) → ar' .fst ≡ sucV A
           → Ext (ar' ∷ s' ∷ ya ∷ c₁ ∷ s₁ ∷ e' ∷ a ∷ t ∷ s ∷ δ) (R.bqBody q c))
        → ⟨ δ ⊨ R.bqRel q c ⟩♯
  bq-in q c g = bothAll-in i3 (subSucAt (sh 15 T) i12 i0 (extB i9 i17 (R.bqBody q c))) δ
    (λ t a s s∈ t∈ a∈ er →
      subSucAt-in (sh 15 T) i12 i0 (extB i9 i17 (R.bqBody q c)) (a ∷ t ∷ s ∷ δ)
        (λ c₁ ya ar' s₁ s' e' e'∈ ee e es → g t a s c₁ ya ar' s₁ s' e' er e'∈ ee e es))
  atom-out : (rel : Formula S (18 + m)) → ⟨ δ ⊨ R.atomRel rel ⟩♯
           → (t u : S) → Rv ≡ pr (t .fst) (u .fst)
           → ∥ Σ[ s ∶ S ] Ext (u ∷ t ∷ s ∷ δ) (R.atomBody rel) ∥♯[ ℓ ]
  atom-out rel h t u er = ∣ container r t u er .fst , useBoth i3 δ t u er (extB i3 i11 (R.atomBody rel)) h ∣♯
  atom-in : (rel : Formula S (18 + m))
          → ((t u s : S) → Rv ≡ pr (t .fst) (u .fst) → Ext (u ∷ t ∷ s ∷ δ) (R.atomBody rel))
          → ⟨ δ ⊨ R.atomRel rel ⟩♯
  atom-in rel g = bothAll-in i3 (extB i3 i11 (R.atomBody rel)) δ (λ t u s s∈ t∈ u∈ er → g t u s er)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bridge (W : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
  private module DB = Semantic.DB W
  private module Sem = Semantic.SemB W
  private
    open Sem.At DB.SM id using () renaming ( _⊨_ to _⊨ᴮ_ ; ⟦_⟧ to ⟦_⟧ᴮ )
    Meaning : ∀ {n} → Formula Ab n → Vec DB.SM n → Ω♯ ℓ
    Meaning ψ δ = δ ⊨ᴮ mapFo DB.ι ψ
  private
    Wv = W .fst
  toS : ∀ {n} → Formula Ab n → Formula S n
  toS = mapFo (asConst W)
  SatW : ∀ {n} → Formula Ab n → S
  SatW ψ = Sat W (toS ψ)
  Sat-out : ∀ {n} (ψ : Formula Ab n) (z : S) → z .fst ∈ᵗ (SatW ψ) .fst
          → z .fst ∈ᵗ (envSet W n) .fst × ⟨ (z ∷ []) ⊨ cond W (toS ψ) ⟩♯
  Sat-out ψ z h = subst ⟨_⟩♯ (Sat-mem W (toS ψ) z) h
  Sat-in : ∀ {n} (ψ : Formula Ab n) (z : S) → z .fst ∈ᵗ (envSet W n) .fst
         → ⟨ (z ∷ []) ⊨ cond W (toS ψ) ⟩♯ → z .fst ∈ᵗ (SatW ψ) .fst
  Sat-in ψ z hz hc = subst ⟨_⟩♯ (sym (Sat-mem W (toS ψ) z)) (hz , hc)
  private
    extension-path : ∀ {n} (ψ : Formula Ab n) (P : S → Ω♯ ℓ)
                   → ((z : S) → ((z ∷ []) ⊨ cond W (toS ψ)) ≡ P z)
                   → ExtFact ((SatW ψ) .fst) ((envSet W n) .fst) (λ z → ⟨ P z ⟩♯)
    extension-path ψ P e =
        (λ z hz → Sat-out ψ z hz .fst , subst ⟨_⟩♯ (e z) (Sat-out ψ z hz .snd))
      , (λ z hz hp → Sat-in ψ z hz (subst ⟨_⟩♯ (sym (e z)) hp))
  botBridge : (n : ℕ) {k : ℕ} (env : Vec S k)
            → ExtFact ((SatW (⊥̇ {n = n})) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨ ⊥̇ ⟩♯)
  botBridge n env = (λ z hz → Sat-out ⊥̇ z hz .fst , Sat-out ⊥̇ z hz .snd) , (λ z hz b → ⊥*-rec b)
  andBridge : ∀ {n} (a b : Formula Ab n) {k : ℕ} (env : Vec S k) (ya yb : Fin k)
            → (lookup ya env) .fst ≡ (SatW a) .fst → (lookup yb env) .fst ≡ (SatW b) .fst
            → ExtFact ((SatW (a ∧̇ b)) .fst) ((envSet W n) .fst)
                (λ z → ⟨ (z ∷ env) ⊨ (var i0 ∈̇ var (suc ya)) ∧̇ (var i0 ∈̇ var (suc yb)) ⟩♯)
  andBridge a b env ya yb qa qb = extension-path (a ∧̇ b)
    (λ z → (z ∷ env) ⊨ (var i0 ∈̇ var (suc ya)) ∧̇ (var i0 ∈̇ var (suc yb)))
    (λ z i → (z .fst ∈ sym qa i) ∧̃ (z .fst ∈ sym qb i))
  orBridge : ∀ {n} (a b : Formula Ab n) {k : ℕ} (env : Vec S k) (ya yb : Fin k)
           → (lookup ya env) .fst ≡ (SatW a) .fst → (lookup yb env) .fst ≡ (SatW b) .fst
           → ExtFact ((SatW (a ∨̇ b)) .fst) ((envSet W n) .fst)
               (λ z → ⟨ (z ∷ env) ⊨ (var i0 ∈̇ var (suc ya)) ∨̇ (var i0 ∈̇ var (suc yb)) ⟩♯)
  orBridge a b env ya yb qa qb = extension-path (a ∨̇ b)
    (λ z → (z ∷ env) ⊨ (var i0 ∈̇ var (suc ya)) ∨̇ (var i0 ∈̇ var (suc yb)))
    (λ z i → (z .fst ∈ sym qa i) ∨̃ (z .fst ∈ sym qb i))
  impBridge : ∀ {n} (a b : Formula Ab n) {k : ℕ} (env : Vec S k) (ya yb : Fin k)
            → (lookup ya env) .fst ≡ (SatW a) .fst → (lookup yb env) .fst ≡ (SatW b) .fst
            → ExtFact ((SatW (a ⇒̇ b)) .fst) ((envSet W n) .fst)
                (λ z → ⟨ (z ∷ env) ⊨ (var i0 ∈̇ var (suc ya)) ⇒̇ (var i0 ∈̇ var (suc yb)) ⟩♯)
  impBridge a b env ya yb qa qb = extension-path (a ⇒̇ b)
    (λ z → (z ∷ env) ⊨ (var i0 ∈̇ var (suc ya)) ⇒̇ (var i0 ∈̇ var (suc yb)))
    (λ z i → (z .fst ∈ sym qa i) ⇒̃ (z .fst ∈ sym qb i))
  quEx quAll : ∀ {k} → Fin k → Fin k → Formula S (1 + k)
  quEx wi yai = ∃̇∈ (var (suc wi)) (∃̇∈ (var (suc (suc yai))) (consAtL i0 i1 i2))
  quAll wi yai = ∀̇∈ (var (suc wi)) (∃̇∈ (var (suc (suc yai))) (consAtL i0 i1 i2))
  private
    direct-extension : ∀ {n} (ψ : Formula Ab n) (P : S → Ω♯ ℓ)
      → ((δ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W δ → ⟨ Meaning ψ δ ⟩♯ → ⟨ P z ⟩♯)
      → ((δ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W δ → ⟨ P z ⟩♯ → ⟨ Meaning ψ δ ⟩♯)
      → ExtFact ((SatW ψ) .fst) ((envSet W n) .fst) (λ z → ⟨ P z ⟩♯)
    direct-extension {n} ψ P f b = out , inn
      where
      out : (z : S) → z .fst ∈ᵗ (SatW ψ) .fst → z .fst ∈ᵗ (envSet W n) .fst × ⟨ P z ⟩♯
      out z hz = Sat-out ψ z hz .fst , recΩ (P z)
        (λ { (δ , q) → f δ z q (subst ⟨_⟩♯ (Semantic.Sat-small-spec W ψ δ z q) hz) })
        (Semantic.envSet-vectors W z (Sat-out ψ z hz .fst))
      inn : (z : S) → z .fst ∈ᵗ (envSet W n) .fst → ⟨ P z ⟩♯ → z .fst ∈ᵗ (SatW ψ) .fst
      inn z hz hp = recΩ (z .fst ∈ (SatW ψ) .fst)
        (λ { (δ , q) → subst ⟨_⟩♯ (sym (Semantic.Sat-small-spec W ψ δ z q)) (b δ z q hp) })
        (Semantic.envSet-vectors W z hz)
    child : ∀ {n k} (a : Formula Ab (suc n)) (δ : Vec DB.SM n) (x : DB.SM)
      (γ : Vec S k) (zi yai : Fin k) → (lookup zi γ) .fst ≡ Semantic.graph W δ
      → (lookup yai γ) .fst ≡ (SatW a) .fst
      → ((Semantic.intoL W x ∷ γ) ⊨ ∃̇∈ (var (suc yai)) (consAtL i0 i1 (sh 2 zi)))
        ≡ Meaning a (x ∷ δ)
    child a δ x γ zi yai qz qa = hProp♯≡ out inn
      where
      out : ⟨ (Semantic.intoL W x ∷ γ) ⊨ ∃̇∈ (var (suc yai)) (consAtL i0 i1 (sh 2 zi)) ⟩♯
          → ⟨ Meaning a (x ∷ δ) ⟩♯
      out = recΩ (Meaning a (x ∷ δ)) (λ { (e , he , hc) →
        subst ⟨_⟩♯ (Semantic.Sat-small-spec W a (x ∷ δ) e
          (Semantic.consAtL-out W δ x (e ∷ Semantic.intoL W x ∷ γ) i0 i1 (sh 2 zi) qz refl hc))
          (subst (λ X → e .fst ∈ᵗ X) qa he) })
      inn : ⟨ Meaning a (x ∷ δ) ⟩♯
          → ⟨ (Semantic.intoL W x ∷ γ) ⊨ ∃̇∈ (var (suc yai)) (consAtL i0 i1 (sh 2 zi)) ⟩♯
      inn h = ∣ Semantic.envFor W (x ∷ δ)
        , subst (λ X → (Semantic.envFor W (x ∷ δ)) .fst ∈ᵗ X) (sym qa)
          (subst ⟨_⟩♯ (sym (Semantic.Sat-small-spec W a (x ∷ δ) (Semantic.envFor W (x ∷ δ))
            (Semantic.envFor-graph W (x ∷ δ)))) h)
        , Semantic.consAtL-in W δ x (Semantic.envFor W (x ∷ δ) ∷ Semantic.intoL W x ∷ γ)
            i0 i1 (sh 2 zi) qz refl (Semantic.envFor-graph W (x ∷ δ)) ∣♯
  exBridge : ∀ {n} (a : Formula Ab (suc n)) {k : ℕ} (γ : Vec S k) (wi yai : Fin k)
           → (lookup wi γ) .fst ≡ Wv → (lookup yai γ) .fst ≡ (SatW a) .fst
           → ExtFact ((SatW (∃̇ a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ γ) ⊨ quEx wi yai ⟩♯)
  exBridge a γ wi yai qw qa = direct-extension (∃̇ a) (λ z → (z ∷ γ) ⊨ quEx wi yai)
    (λ δ z qz → map♯ (λ { (x , h) → Semantic.intoL W x
      , subst (λ X → x .fst ∈ᵗ X) (sym qw) (x .snd)
      , subst ⟨_⟩♯ (sym (child a δ x (z ∷ γ) i0 (suc yai) qz qa)) h }))
    (λ δ z qz → map♯ (λ { (x , hx , h) → (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
      , subst ⟨_⟩♯ (child a δ (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
        (z ∷ γ) i0 (suc yai) qz qa) h }))
  allBridge : ∀ {n} (a : Formula Ab (suc n)) {k : ℕ} (γ : Vec S k) (wi yai : Fin k)
            → (lookup wi γ) .fst ≡ Wv → (lookup yai γ) .fst ≡ (SatW a) .fst
            → ExtFact ((SatW (∀̇ a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ γ) ⊨ quAll wi yai ⟩♯)
  allBridge a γ wi yai qw qa = direct-extension (∀̇ a) (λ z → (z ∷ γ) ⊨ quAll wi yai)
    (λ δ z qz h x hx → subst ⟨_⟩♯
      (sym (child a δ (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx) (z ∷ γ) i0 (suc yai) qz qa))
      (h (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)))
    (λ δ z qz h x → subst ⟨_⟩♯ (child a δ x (z ∷ γ) i0 (suc yai) qz qa)
      (h (Semantic.intoL W x) (subst (λ X → x .fst ∈ᵗ X) (sym qw) (x .snd))))
  bqAll bqEx : ∀ {k} → Fin k → Fin k → Fin k → Fin k → Fin k → Formula S (1 + k)
  bqAll wi ti yai N0i N1i =
    ∀̇∈ (var (suc wi)) (tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i))
      ⇒̇ ∀̇∈ (var (suc (suc wi))) ((var i0 ∈̇ var i1) ⇒̇ ∃̇∈ (var (suc (suc (suc yai)))) (consAtL i0 i1 i3)))
  bqEx wi ti yai N0i N1i =
    ∃̇∈ (var (suc wi)) (tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i))
      ∧̇ ∃̇∈ (var (suc (suc wi))) ((var i0 ∈̇ var i1) ∧̇ ∃̇∈ (var (suc (suc (suc yai)))) (consAtL i0 i1 i3)))
  private
    value : ∀ {n} → Term Ab n → Vec DB.SM n → DB.SM
    value t δ = ⟦ mapTm DB.ι t ⟧ᴮ δ
    term-out : ∀ {n} (t : Term Ab n) (δ : Vec DB.SM n) (z v : S)
      → z .fst ≡ Semantic.graph W δ → TmIsV (ct t) (z .fst) (v .fst)
      → v .fst ≡ (value t δ) .fst
    term-out (con q) δ z v qz = recΩ (PathΩ (v .fst) ((value (con q) δ) .fst))
      (λ { (inl e) → sym (pr-inj e .snd)
         ; (inr (i , e , _)) → ⊥₀-rec (znots (#-inj′ {0} {1} (pr-inj e .fst))) })
    term-out (var i) δ z v qz = recΩ (PathΩ (v .fst) ((value (var i) δ) .fst))
      (λ { (inl e) → ⊥₀-rec (snotz (#-inj′ {1} {0} (pr-inj e .fst)))
         ; (inr (j , e , hp)) → subst ⟨_⟩♯ (lookup-spec (Semantic.values W δ) i (v .fst))
             (subst2 (λ a E → pr a (v .fst) ∈ᵗ E) (sym (pr-inj e .snd)) qz hp) })
    term-in : ∀ {n} (t : Term Ab n) (δ : Vec DB.SM n) (z v : S)
      → z .fst ≡ Semantic.graph W δ → v .fst ≡ (value t δ) .fst
      → TmIsV (ct t) (z .fst) (v .fst)
    term-in (con q) δ z v qz e = ∣ inl (cong (pr (# 0)) (sym e)) ∣♯
    term-in (var i) δ z v qz e = ∣ inr (# (toℕ i) , refl
      , subst (λ E → pr (# (toℕ i)) (v .fst) ∈ᵗ E) (sym qz)
          (subst ⟨_⟩♯ (sym (lookup-spec (Semantic.values W δ) i (v .fst))) e)) ∣♯
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module BqBridge {n : ℕ} (t : Term Ab n) (a : Formula Ab (suc n)) {k : ℕ} (Γ : Vec S k)
    (wi ti yai N0i N1i : Fin k)
    (qw : (lookup wi Γ) .fst ≡ Wv) (qt : (lookup ti Γ) .fst ≡ ct t) (qa : (lookup yai Γ) .fst ≡ (SatW a) .fst)
    (q0 : (lookup N0i Γ) .fst ≡ # 0) (q1 : (lookup N1i Γ) .fst ≡ # 1) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      tmOut : (z v : S) → ⟨ (v ∷ z ∷ Γ) ⊨ tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)) ⟩♯
            → TmIsV (ct t) (z .fst) (v .fst)
      tmOut z v h = subst (λ u → TmIsV u (z .fst) (v .fst)) qt
        (tmIs-out (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)) (v ∷ z ∷ Γ) q0 q1 h)
      tmIn' : (z v : S) → TmIsV (ct t) (z .fst) (v .fst)
            → ⟨ (v ∷ z ∷ Γ) ⊨ tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)) ⟩♯
      tmIn' z v h = tmIs-in (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)) (v ∷ z ∷ Γ) q0 q1
        (subst (λ u → TmIsV u (z .fst) (v .fst)) (sym qt) h)
      bound : Vec DB.SM n → S
      bound δ = Semantic.intoL W (value t δ)
      bound∈W : (δ : Vec DB.SM n) → (bound δ) .fst ∈ᵗ (lookup wi Γ) .fst
      bound∈W δ = subst (λ X → (value t δ) .fst ∈ᵗ X)
        (sym qw) ((value t δ) .snd)
      bound-term : (δ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W δ
                 → TmIsV (ct t) (z .fst) ((bound δ) .fst)
      bound-term δ z qz = term-in t δ z (bound δ) qz refl
      bound-read : (δ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W δ
                 → ⟨ (bound δ ∷ z ∷ Γ)
                     ⊨ tmIs (suc (suc ti)) i1 i0
                         (suc (suc N0i)) (suc (suc N1i)) ⟩♯
      bound-read δ z qz = tmIn' z (bound δ) (bound-term δ z qz)
    allInBridge : ExtFact ((SatW (∀̇∈ t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ Γ) ⊨ bqAll wi ti yai N0i N1i ⟩♯)
    allInBridge = direct-extension (∀̇∈ t a) (λ z → (z ∷ Γ) ⊨ bqAll wi ti yai N0i N1i)
      (λ δ z qz h v hv ht x hx hxv → subst ⟨_⟩♯
        (sym (child a δ (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
          (v ∷ z ∷ Γ) i1 (sh 2 yai) qz qa))
        (h (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
          (subst (λ V → x .fst ∈ᵗ V) (term-out t δ z v qz (tmOut z v ht)) hxv)))
      (λ δ z qz h x hx → subst ⟨_⟩♯
        (child a δ x (bound δ ∷ z ∷ Γ) i1 (sh 2 yai) qz qa)
        (h (bound δ) (bound∈W δ) (bound-read δ z qz)
          (Semantic.intoL W x) (subst (λ X → x .fst ∈ᵗ X) (sym qw) (x .snd)) hx))
    exInBridge : ExtFact ((SatW (∃̇∈ t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ Γ) ⊨ bqEx wi ti yai N0i N1i ⟩♯)
    exInBridge = direct-extension (∃̇∈ t a) (λ z → (z ∷ Γ) ⊨ bqEx wi ti yai N0i N1i)
      (λ δ z qz → map♯ (λ { (x , hx , h) → bound δ
        , bound∈W δ
        , bound-read δ z qz
        , ∣ Semantic.intoL W x , subst (λ X → x .fst ∈ᵗ X) (sym qw) (x .snd) , hx
            , subst ⟨_⟩♯ (sym (child a δ x (bound δ ∷ z ∷ Γ) i1 (sh 2 yai) qz qa)) h ∣♯ }))
      (λ δ z qz → rec∥ (λ { (v , hv , ht , h) → map♯
        (λ { (x , hx , hxv , hc) → (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
          , subst (λ V → x .fst ∈ᵗ V) (term-out t δ z v qz (tmOut z v ht)) hxv
          , subst ⟨_⟩♯ (child a δ (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
              (v ∷ z ∷ Γ) i1 (sh 2 yai) qz qa) hc }) h }))
```

</div>
</details>

```agda
  atomEx : ∀ {k} → Fin k → Fin k → Fin k → Fin k → Fin k → Formula S (3 + k) → Formula S (1 + k)
  atomEx wi ti ui N0i N1i rel =
    ∃̇∈ (var (suc wi)) (∃̇∈ (var (suc (suc wi)))
      (tmIs (suc (suc (suc ti))) i2 i1 (sh 3 N0i) (sh 3 N1i)
        ∧̇ (tmIs (suc (suc (suc ui))) i2 i0 (sh 3 N0i) (sh 3 N1i) ∧̇ rel)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module AtomBridge {n : ℕ} (t u : Term Ab n) {k : ℕ} (Γ : Vec S k)
    (wi ti ui N0i N1i : Fin k)
    (qw : (lookup wi Γ) .fst ≡ Wv) (qt : (lookup ti Γ) .fst ≡ ct t) (qu : (lookup ui Γ) .fst ≡ ct u)
    (q0 : (lookup N0i Γ) .fst ≡ # 0) (q1 : (lookup N1i Γ) .fst ≡ # 1)
    (op : ∀ {j} → Term Ab j → Term Ab j → Formula Ab j)
    (R : V♯ → V♯ → Type (ℓ-suc ℓ))
    (rel : Formula S (3 + k))
    (agree : (z v x : S) → (⟨ (x ∷ v ∷ z ∷ Γ) ⊨ rel ⟩♯ → R (v .fst) (x .fst))
                           × (R (v .fst) (x .fst) → ⟨ (x ∷ v ∷ z ∷ Γ) ⊨ rel ⟩♯))
    (cnd-out : (δ : Vec DB.SM n) → ⟨ Meaning (op t u) δ ⟩♯ → R ((value t δ) .fst) ((value u δ) .fst))
    (cnd-in : (δ : Vec DB.SM n) → R ((value t δ) .fst) ((value u δ) .fst) → ⟨ Meaning (op t u) δ ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      δ3 : (z v x : S) → Vec S (3 + k)
      δ3 z v x = x ∷ v ∷ z ∷ Γ
      tOut : (z v x : S) → ⟨ δ3 z v x ⊨ tmIs (suc (suc (suc ti))) i2 i1 (sh 3 N0i) (sh 3 N1i) ⟩♯ → TmIsV (ct t) (z .fst) (v .fst)
      tOut z v x h = subst (λ w → TmIsV w (z .fst) (v .fst)) qt
        (tmIs-out (suc (suc (suc ti))) i2 i1 (sh 3 N0i) (sh 3 N1i) (δ3 z v x) q0 q1 h)
      uOut : (z v x : S) → ⟨ δ3 z v x ⊨ tmIs (suc (suc (suc ui))) i2 i0 (sh 3 N0i) (sh 3 N1i) ⟩♯ → TmIsV (ct u) (z .fst) (x .fst)
      uOut z v x h = subst (λ w → TmIsV w (z .fst) (x .fst)) qu
        (tmIs-out (suc (suc (suc ui))) i2 i0 (sh 3 N0i) (sh 3 N1i) (δ3 z v x) q0 q1 h)
      tIn : (z v x : S) → TmIsV (ct t) (z .fst) (v .fst) → ⟨ δ3 z v x ⊨ tmIs (suc (suc (suc ti))) i2 i1 (sh 3 N0i) (sh 3 N1i) ⟩♯
      tIn z v x h = tmIs-in (suc (suc (suc ti))) i2 i1 (sh 3 N0i) (sh 3 N1i) (δ3 z v x) q0 q1
        (subst (λ w → TmIsV w (z .fst) (v .fst)) (sym qt) h)
      uIn : (z v x : S) → TmIsV (ct u) (z .fst) (x .fst) → ⟨ δ3 z v x ⊨ tmIs (suc (suc (suc ui))) i2 i0 (sh 3 N0i) (sh 3 N1i) ⟩♯
      uIn z v x h = tmIs-in (suc (suc (suc ui))) i2 i0 (sh 3 N0i) (sh 3 N1i) (δ3 z v x) q0 q1
        (subst (λ w → TmIsV w (z .fst) (x .fst)) (sym qu) h)
    atomBridge : ExtFact ((SatW (op t u)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ Γ) ⊨ atomEx wi ti ui N0i N1i rel ⟩♯)
    atomBridge = direct-extension (op t u) (λ z → (z ∷ Γ) ⊨ atomEx wi ti ui N0i N1i rel) out inn
      where
      out : (δ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W δ → ⟨ Meaning (op t u) δ ⟩♯
          → ⟨ (z ∷ Γ) ⊨ atomEx wi ti ui N0i N1i rel ⟩♯
      out δ z qz h = ∣ v , subst (λ X → v .fst ∈ᵗ X) (sym qw) ((value t δ) .snd)
        , ∣ x , subst (λ X → x .fst ∈ᵗ X) (sym qw) ((value u δ) .snd)
          , tIn z v x (term-in t δ z v qz refl)
          , uIn z v x (term-in u δ z x qz refl)
          , agree z v x .snd (cnd-out δ h) ∣♯ ∣♯
        where
        v x : S
        v = Semantic.intoL W (value t δ)
        x = Semantic.intoL W (value u δ)
      inn : (δ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W δ
          → ⟨ (z ∷ Γ) ⊨ atomEx wi ti ui N0i N1i rel ⟩♯ → ⟨ Meaning (op t u) δ ⟩♯
      inn δ z qz = recΩ (Meaning (op t u) δ) (λ { (v , hv , h) →
        recΩ (Meaning (op t u) δ) (λ { (x , hx , ht , hu , hr) →
          cnd-in δ (subst2 R (term-out t δ z v qz (tOut z v x ht))
            (term-out u δ z x qz (uOut z v x hu)) (agree z v x .fst hr)) }) h })
```

</div>
</details>

</div>
</details>

