```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Pinning recursion on a subcode-closed domain
<!--zh-->
# 在对子码封闭的定义域上钉扎递归
<!--ja-->
# 部分符号で閉じた領域上で再帰を固定する
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter proves that, over an index set closed under subcodes, a table that satisfies the table specification records at each of its keys the recursively defined satisfaction set (`pinned`{.Agda}), so the recursion is pinned to that index set. Conversely, it derives the clauses of the specification from the canonical data for the carrier, the tags and the environment tower (`SatHoldsC`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明：在对子码封闭的索引集上，满足表规格的表在它的每个键处记录的正是递归定义的满足关系集 (`pinned`{.Agda})，于是递归被固定在这个索引集上。反过来，本章由载体、标签与环境塔的规范数据推出该规格的各条子句 (`SatHoldsC`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、部分符号について閉じた添字集合の上で、表の仕様を満たす表が各鍵に記録するのは再帰的に定義された充足関係の集合であることを証明する (`pinned`{.Agda})。こうして再帰はその添字集合に固定される。逆に、台、タグ、環境の塔についての標準的なデータから、その仕様の各節を導く (`SatHoldsC`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.PinnedRecursion {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; ∥_∥♯[_]; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; Term; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇∈; ∀̇∈; ∃̇_; ∀̇_ )
import FOL.Absoluteness
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapFo-comp )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; Path♯; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫ )
open import V.Constructions {ℓ} Ωr using ( #_; sucV )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #-inj′; module VCode )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Coding.Model {ℓ} Ωr using ( module LCode; prʟ-fst; codeBridge )
open import L.Coding.Expressions {ℓ} Ωr using ( consAtL )
open import L.Coding.Closure {ℓ} Ωr using
  ( closedAt; binShapeAt; unShapeAt; bothSameAt; oneSuccAt; succSndAt
  ; binSameClosed-out; unSuccClosed-out; binSuccClosed-out )
open import L.Coding.EnvironmentSet {ℓ} Ωr using ( envSet )
open import L.Coding.CodeConstructibility {ℓ} Ωr using ( sglʟ; cupʟ; tree; tree-inv )
open import L.Coding.CodeSet {ℓ} Ωr using ( AllCodes; AllCodes-out; keyS; codeS )
open import L.Coding.Satisfaction {ℓ} Ωr using ( Sat )
open import L.Coding.SatisfactionBridge {ℓ} Ωr using ( asConst )
open import L.Coding.SatisfactionTable {ℓ} Ωr using
  ( keyʟ; slot; satTable; entry-out; inSlot; ent-slot ) renaming ( total to slotTotal )
open import L.Coding.Quantification {ℓ} Ωr using
  ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; sh; i0; i1; i2; i3; i4; i7; i8
  ; fstS; sndS; bigAnd-in; bigAnd-out )
open import L.Coding.EnvironmentTower {ℓ} Ωr using ( nn; towerAt; module TowerRead )
open import L.Coding.CodeDomain {ℓ} Ωr using ( Tags )
open import L.Coding.CodeAlphabet {ℓ} Ωr using ( module Alphabet )
open import L.Coding.SatisfactionClauses {ℓ} Ωr using ( tmIs; tableAt; module Clause; module Rel )
open import L.Coding.SatisfactionClauseSemantics {ℓ} Ωr using
  ( extB-out; extB-in; ExtFact; ext-unique; module Frame; module RelRead; module Bridge )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  PathΩ : V♯ → V♯ → Ω♯ ℓ
  PathΩ x y = Path♯ x y , nullPath x y

  recP : ∀ {ℓx} {X : Type ℓx} (u v : V♯) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
  recP u v f t = recΩ (PathΩ u v) f t
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  keyBridge : ∀ {n} (ψ : Formula ⟪ A .fst ⟫ n)
            → (keyS A ψ) .fst ≡ (keyʟ (mapFo (asConst A) ψ)) .fst
  keyBridge {n} ψ =
      cong (pr (# n))
        ( cong (λ χ → VCode.⌜ χ ⌝) (sym (mapFo-comp (asConst A) (λ p → p .fst) ψ))
        ∙ sym (codeBridge (mapFo (asConst A) ψ)) )
    ∙ cong (λ w → pr w ((LCode.⌜ mapFo (asConst A) ψ ⌝) .fst))
        (sym (numeralL-fst n))
    ∙ sym (prʟ-fst (numeralL n) LCode.⌜ mapFo (asConst A) ψ ⌝)
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Match (W : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
```

```agda
  MatchN : ∀ {n} → ℕ → Formula Ab n → V♯ → Type (ℓ-suc ℓ)
  MatchN {n} 0 ψ r = Σ[ t ∶ Term Ab n ] Σ[ u ∶ Term Ab n ] ((ψ ≡ t ∈̇ u) × (r ≡ pr (ct t) (ct u)))
  MatchN {n} 1 ψ r = Σ[ t ∶ Term Ab n ] Σ[ u ∶ Term Ab n ] ((ψ ≡ t ≐ u) × (r ≡ pr (ct t) (ct u)))
  MatchN {n} 2 ψ r = Σ[ a ∶ Formula Ab n ] Σ[ b ∶ Formula Ab n ] ((ψ ≡ a ∧̇ b) × (r ≡ pr (cd a) (cd b)))
  MatchN {n} 3 ψ r = Σ[ a ∶ Formula Ab n ] Σ[ b ∶ Formula Ab n ] ((ψ ≡ a ∨̇ b) × (r ≡ pr (cd a) (cd b)))
```

```agda
  MatchN {n} 4 ψ r = Σ[ a ∶ Formula Ab n ] Σ[ b ∶ Formula Ab n ] ((ψ ≡ a ⇒̇ b) × (r ≡ pr (cd a) (cd b)))
  MatchN 5 ψ r = (ψ ≡ ⊥̇) × (r ≡ # 0)
  MatchN {n} 6 ψ r = Σ[ a ∶ Formula Ab (suc n) ] ((ψ ≡ ∃̇ a) × (r ≡ cd a))
  MatchN {n} 7 ψ r = Σ[ a ∶ Formula Ab (suc n) ] ((ψ ≡ ∀̇ a) × (r ≡ cd a))
  MatchN {n} 8 ψ r = Σ[ t ∶ Term Ab n ] Σ[ a ∶ Formula Ab (suc n) ] ((ψ ≡ ∀̇∈ t a) × (r ≡ pr (ct t) (cd a)))
```

```agda
  MatchN {n} 9 ψ r = Σ[ t ∶ Term Ab n ] Σ[ a ∶ Formula Ab (suc n) ] ((ψ ≡ ∃̇∈ t a) × (r ≡ pr (ct t) (cd a)))
  MatchN (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) ψ r = ⊥*
```

```agda
  private
    at : ∀ {n} (ψ : Formula Ab n) (j k : ℕ) (r : V♯) → pr (# j) (cd ψ) ≡ pr (# j) (cd ψ)
       → MatchN j ψ r → (r' : V♯) → pr (# j) r ≡ pr (# k) r' → MatchN k ψ r'
    at ψ j k r _ mj r' e =
      subst2 (λ i x → MatchN i ψ x) (#-inj′ (pr-inj e .fst)) (pr-inj e .snd) mj
```

```agda
  matchAt : ∀ {n} (ψ : Formula Ab n) (k : ℕ) (r : V♯) → cd ψ ≡ pr (# k) r → MatchN k ψ r
  matchAt (t ∈̇ u) k r e = at (t ∈̇ u) 0 k _ refl (t , u , (refl , refl)) r e
  matchAt (t ≐ u) k r e = at (t ≐ u) 1 k _ refl (t , u , (refl , refl)) r e
  matchAt (a ∧̇ b) k r e = at (a ∧̇ b) 2 k _ refl (a , b , (refl , refl)) r e
  matchAt (a ∨̇ b) k r e = at (a ∨̇ b) 3 k _ refl (a , b , (refl , refl)) r e
```

```agda
  matchAt (a ⇒̇ b) k r e = at (a ⇒̇ b) 4 k _ refl (a , b , (refl , refl)) r e
  matchAt ⊥̇ k r e = at ⊥̇ 5 k _ refl (refl , refl) r e
  matchAt (∃̇ a) k r e = at (∃̇ a) 6 k _ refl (a , (refl , refl)) r e
  matchAt (∀̇ a) k r e = at (∀̇ a) 7 k _ refl (a , (refl , refl)) r e
  matchAt (∀̇∈ t a) k r e = at (∀̇∈ t a) 8 k _ refl (t , a , (refl , refl)) r e
```

```agda
  matchAt (∃̇∈ t a) k r e = at (∃̇∈ t a) 9 k _ refl (t , a , (refl , refl)) r e
```

```agda
  decodeAll : (c : S) → c .fst ∈ᵗ (AllCodes W) .fst → (n : ℕ) (z : V♯) → c .fst ≡ pr (# n) z
            → ∥ Σ[ ψ ∶ Formula Ab n ] (z ≡ cd ψ) ∥♯[ ℓ ]
  decodeAll c c∈ n z e = map♯
    (λ { (n₁ , ψ₁ , e₁) →
      let q = pr-inj (sym e₁ ∙ e)
          nq = #-inj′ (q .fst)
      in subst (Formula Ab) nq ψ₁ , (sym (q .snd) ∙ sym (cd-subst nq ψ₁)) })
    (AllCodes-out W c c∈)
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SatSoundC {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
  (hE : ⟨ γ ⊨ towerAt E w (N f0) ⟩♯) (hcl : ⟨ γ ⊨ closedAt C ⟩♯)
  (hT : ⟨ γ ⊨ tableAt T w C E N ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
```

```agda
  open Bridge W
  private
    Tv = (lookup T γ) .fst
    Cv = (lookup C γ) .fst
    Ev = (lookup E γ) .fst
```

```agda
    Wv = W .fst
```

```agda
    module TR = TowerRead E w (N f0) γ W qw (tg f0) hE
    module Fr = Frame T w C E N γ tg
    module Cl = Clause T w C E N
    module R = Rel T w N
```

```agda
    hTot = hT .fst
    hOn = hT .snd .fst
    hTen = hT .snd .snd
```

```agda
    cl : (k : Fin 10) → ⟨ γ ⊨ Cl.clause k ⟩♯
    cl = bigAnd-out γ 9 Cl.clause hTen
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
    module Case {n : ℕ} (ψ : Formula Ab n) (k : Fin 10) (rS : S)
      (ep : cd ψ ≡ pr (# (toℕ k)) (rS .fst)) (c∈ : (keyS W ψ) .fst ∈ᵗ Cv)
      (y : S) (mem : pr ((keyS W ψ) .fst) (y .fst) ∈ᵗ Tv) where
```
</summary>
<div class="submodule-fold-content">

```agda
      q∈ : pr (# n) ((envSet W n) .fst) ∈ᵗ Ev
      q∈ = TR.entry-in n
```

```agda
      ep' : (codeS W ψ) .fst ≡ pr ((lookup (N k) γ) .fst) (rS .fst)
      ep' = ep ∙ cong (λ a → pr a (rS .fst)) (sym (tg k))
      δ12 : Vec S (12 + m)
      δ12 = Fr.At.δ12 (nn n) (envSet W n) (keyS W ψ) (codeS W ψ) rS y q∈ refl k ep' mem
      rel : ⟨ δ12 ⊨ R.relN (toℕ k) ⟩♯
```

```agda
      rel = Fr.clause-out k (cl k) (nn n) (envSet W n) (keyS W ψ) (codeS W ψ) rS y q∈ c∈ refl ep mem
      module RR = RelRead T w N δ12
```
</div>
</details>

```agda
    sub : ∀ {n} (a : Formula Ab n) → (keyS W a) .fst ∈ᵗ Cv
        → ∥ Σ[ ya ∶ S ] pr ((keyS W a) .fst) (ya .fst) ∈ᵗ Tv ∥♯[ ℓ ]
    sub a a∈ = Fr.total-out hTot (keyS W a) a∈
```

```agda
  Pinned : ∀ {n} (ψ : Formula Ab n) → Type (ℓ-suc ℓ)
  Pinned ψ = (keyS W ψ) .fst ∈ᵗ Cv
           → (y : S) → pr ((keyS W ψ) .fst) (y .fst) ∈ᵗ Tv → y .fst ≡ (SatW ψ) .fst
```

```agda
  private
```

```agda
    payS : ∀ {n} (ψ : Formula Ab n) (k : ℕ) (r : V♯) → cd ψ ≡ pr (# k) r → S
    payS ψ k r e = sndS (codeS W ψ) (# k) r e
```

```agda
    binCase : ∀ {n} (op : ∀ {j} → Formula S j → Formula S j → Formula S j)
              (opA : Formula Ab n → Formula Ab n → Formula Ab n) (k : Fin 10)
              (a b : Formula Ab n) (code : cd (opA a b) ≡ pr (# (toℕ k)) (pr (cd a) (cd b)))
              (relIs : R.relN (toℕ k) ≡ R.binRel op)
              (bridge : ∀ {j} (env : Vec S j) (ya yb : Fin j)
```

```agda
                      → (lookup ya env) .fst ≡ (SatW a) .fst → (lookup yb env) .fst ≡ (SatW b) .fst
                      → ExtFact ((SatW (opA a b)) .fst) ((envSet W n) .fst)
                          (λ z → ⟨ (z ∷ env) ⊨ op (var i0 ∈̇ var (suc ya)) (var i0 ∈̇ var (suc yb)) ⟩♯))
            → (cl2 : (keyS W (opA a b)) .fst ∈ᵗ Cv
                   → (keyS W a) .fst ∈ᵗ Cv × (keyS W b) .fst ∈ᵗ Cv)
```

```agda
            → Pinned a → Pinned b → Pinned (opA a b)
    binCase {n} op opA k a b code relIs bridge cl2 ia ib c∈ y mem =
      recP _ _ (λ { (ya , ma) → recP _ _ (λ { (yb , mb) →
        recP _ _
          (λ { (s , s₁ , e₁ , s₂ , e₂ , ext) →
```

```agda
            let env = yb ∷ keyS W b ∷ s₂ ∷ e₂ ∷ ya ∷ keyS W a ∷ s₁ ∷ e₁ ∷ codeS W b ∷ codeS W a ∷ s ∷ K.δ12
                P : S → Type (ℓ-suc ℓ)
                P z = ⟨ (z ∷ env) ⊨ R.binBody op ⟩♯
            in ext-unique y (SatW (opA a b)) (envSet W n) P ext
                 (bridge env i4 i0 (ia (cl2 c∈ .fst) ya ma) (ib (cl2 c∈ .snd) yb mb)) })
```

```agda
          (K.RR.bin-out op (subst (λ φ → ⟨ K.δ12 ⊨ φ ⟩♯) relIs K.rel)
             (codeS W a) (codeS W b) (keyS W a) ya (keyS W b) yb refl ma refl mb refl) })
        (sub b (cl2 c∈ .snd)) })
        (sub a (cl2 c∈ .fst))
      where
```

```agda
      module K = Case (opA a b) k (payS (opA a b) (toℕ k) (pr (cd a) (cd b)) code) code c∈ y mem
```

```agda
    quCase : ∀ {n} (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
             (qA : Formula Ab (suc n) → Formula Ab n) (k : Fin 10)
             (a : Formula Ab (suc n)) (code : cd (qA a) ≡ pr (# (toℕ k)) (cd a))
             (relIs : R.relN (toℕ k) ≡ R.quRel q)
             (bridge : ∀ {j} (env : Vec S j) (wi yai : Fin j)
```

```agda
                     → (lookup wi env) .fst ≡ Wv → (lookup yai env) .fst ≡ (SatW a) .fst
                     → ExtFact ((SatW (qA a)) .fst) ((envSet W n) .fst)
                         (λ z → ⟨ (z ∷ env) ⊨ q (var (suc wi)) (∃̇∈ (var (suc (suc yai))) (consAtL i0 i1 i2)) ⟩♯))
           → (cl1 : (keyS W (qA a)) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv)
           → Pinned a → Pinned (qA a)
```

```agda
    quCase {n} q qA k a code relIs bridge cl1 ia c∈ y mem =
      recP _ _ (λ { (ya , ma) →
        recP _ _
          (λ { (s , s' , e' , ext) →
            let env = nn (suc n) ∷ s' ∷ ya ∷ keyS W a ∷ s ∷ e' ∷ K.δ12
```

```agda
                P : S → Type (ℓ-suc ℓ)
                P z = ⟨ (z ∷ env) ⊨ R.quBody q ⟩♯
            in ext-unique y (SatW (qA a)) (envSet W n) P ext (bridge env (sh 18 w) i2 qw (ia (cl1 c∈) ya ma)) })
          (K.RR.qu-out q (subst (λ φ → ⟨ K.δ12 ⊨ φ ⟩♯) relIs K.rel) (keyS W a) ya (nn (suc n)) ma refl refl) })
        (sub a (cl1 c∈))
```

```agda
      where
      module K = Case (qA a) k (payS (qA a) (toℕ k) (cd a) code) code c∈ y mem
```

```agda
    bqCase : ∀ {n} (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
             (c : ∀ {j} → Formula S j → Formula S j → Formula S j)
             (qA : Term Ab n → Formula Ab (suc n) → Formula Ab n) (k : Fin 10)
             (t : Term Ab n) (a : Formula Ab (suc n)) (code : cd (qA t a) ≡ pr (# (toℕ k)) (pr (ct t) (cd a)))
             (relIs : R.relN (toℕ k) ≡ R.bqRel q c)
```

```agda
             (body : ∀ {j} → Fin j → Fin j → Fin j → Fin j → Fin j → Formula S (1 + j))
             (bodyIs : ∀ {j} (wi ti yai N0i N1i : Fin j)
                     → body wi ti yai N0i N1i
                     ≡ q (var (suc wi)) (c (tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)))
                         (q (var (suc (suc wi))) (c (var i0 ∈̇ var i1) (∃̇∈ (var (suc (suc (suc yai)))) (consAtL i0 i1 i3))))))
```

```agda
             (bridge : ∀ {j} (env : Vec S j) (wi ti yai N0i N1i : Fin j)
                     → (lookup wi env) .fst ≡ Wv → (lookup ti env) .fst ≡ ct t → (lookup yai env) .fst ≡ (SatW a) .fst
                     → (lookup N0i env) .fst ≡ # 0 → (lookup N1i env) .fst ≡ # 1
                     → ExtFact ((SatW (qA t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨ body wi ti yai N0i N1i ⟩♯))
           → (cl1 : (keyS W (qA t a)) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv)
```

```agda
           → Pinned a → Pinned (qA t a)
    bqCase {n} q c qA k t a code relIs body bodyIs bridge cl1 ia c∈ y mem =
      recP _ _ (λ { (ya , ma) →
        recP _ _
          (λ { (s , s₁ , s' , e' , ext) →
```

```agda
            let env = nn (suc n) ∷ s' ∷ ya ∷ keyS W a ∷ s₁ ∷ e' ∷ codeS W a ∷ tS ∷ s ∷ K.δ12
                P : S → Type (ℓ-suc ℓ)
                P z = ⟨ (z ∷ env) ⊨ R.bqBody q c ⟩♯
            in ext-unique y (SatW (qA t a)) (envSet W n) P ext
                 (subst (λ φ → ExtFact ((SatW (qA t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨ φ ⟩♯))
```

```agda
                    (bodyIs (sh 21 w) i7 i2 (sh 21 (N f0)) (sh 21 (N f1)))
                    (bridge env (sh 21 w) i7 i2 (sh 21 (N f0)) (sh 21 (N f1)) qw refl (ia (cl1 c∈) ya ma) (tg f0) (tg f1))) })
          (K.RR.bq-out q c (subst (λ φ → ⟨ K.δ12 ⊨ φ ⟩♯) relIs K.rel) tS (codeS W a) (keyS W a) ya (nn (suc n)) refl ma refl refl) })
        (sub a (cl1 c∈))
      where
```

```agda
      rS : S
      rS = payS (qA t a) (toℕ k) (pr (ct t) (cd a)) code
      tS : S
      tS = fstS rS (ct t) (cd a) refl
      module K = Case (qA t a) k rS code c∈ y mem
```

```agda
    atomCase : ∀ {n} (opA : ∀ {j} → Term Ab j → Term Ab j → Formula Ab j) (k : Fin 10)
               (t u : Term Ab n) (code : cd (opA t u) ≡ pr (# (toℕ k)) (pr (ct t) (ct u)))
               (rel : Formula S (18 + m))
               (relIs : R.relN (toℕ k) ≡ R.atomRel rel)
               (bridge : ∀ (env : Vec S (15 + m)) (wi ti ui N0i N1i : Fin (15 + m))
```

```agda
                       → (lookup wi env) .fst ≡ Wv → (lookup ti env) .fst ≡ ct t → (lookup ui env) .fst ≡ ct u
                       → (lookup N0i env) .fst ≡ # 0 → (lookup N1i env) .fst ≡ # 1
                       → ExtFact ((SatW (opA t u)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨ atomEx wi ti ui N0i N1i rel ⟩♯))
             → Pinned (opA t u)
    atomCase {n} opA k t u code rel relIs bridge c∈ y mem =
```

```agda
      recP _ _
        (λ { (s , ext) →
          let env = uS ∷ tS ∷ s ∷ K.δ12
              P : S → Type (ℓ-suc ℓ)
              P z = ⟨ (z ∷ env) ⊨ R.atomBody rel ⟩♯
```

```agda
          in ext-unique y (SatW (opA t u)) (envSet W n) P ext
               (bridge env (sh 15 w) i1 i0 (sh 15 (N f0)) (sh 15 (N f1)) qw refl refl (tg f0) (tg f1)) })
        (K.RR.atom-out rel (subst (λ φ → ⟨ K.δ12 ⊨ φ ⟩♯) relIs K.rel) tS uS refl)
      where
      rS : S
```

```agda
      rS = payS (opA t u) (toℕ k) (pr (ct t) (ct u)) code
      tS uS : S
      tS = fstS rS (ct t) (ct u) refl
      uS = sndS rS (ct t) (ct u) refl
      module K = Case (opA t u) k rS code c∈ y mem
```

```agda
    memAgree : ∀ {j} (env : Vec S j) (z v x : S)
             → (⟨ (x ∷ v ∷ z ∷ env) ⊨ var i1 ∈̇ var i0 ⟩♯ → v .fst ∈ᵗ x .fst) × (v .fst ∈ᵗ x .fst → ⟨ (x ∷ v ∷ z ∷ env) ⊨ var i1 ∈̇ var i0 ⟩♯)
    memAgree env z v x = (λ h → h) , (λ h → h)
```

```agda
    eqAgree : ∀ {j} (env : Vec S j) (z v x : S)
            → (⟨ (x ∷ v ∷ z ∷ env) ⊨ var i1 ≐ var i0 ⟩♯ → v .fst ≡ x .fst) × ((v .fst ≡ x .fst) → ⟨ (x ∷ v ∷ z ∷ env) ⊨ var i1 ≐ var i0 ⟩♯)
    eqAgree env z v x = (λ h → h) , (λ h → h)
```

```agda
    clSame : (n k : ℕ) → ⟨ γ ⊨ binShapeAt C k (bothSameAt C) ⟩♯
           → (ψ a b : Formula Ab n) → cd ψ ≡ pr (# k) (pr (cd a) (cd b))
           → (keyS W ψ) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv × (keyS W b) .fst ∈ᵗ Cv
    clSame n k h ψ a b e c∈ =
      binSameClosed-out C k γ h (keyS W ψ) (nn n) (codeS W a) (codeS W b) c∈ (cong (pr (# n)) e)
```

```agda
    clBin : (n k : ℕ) (a b : Formula Ab n)
          → ⟨ γ ⊨ binShapeAt C k (bothSameAt C) ⟩♯
          → (ψ : Formula Ab n) → cd ψ ≡ pr (# k) (pr (cd a) (cd b))
          → (keyS W ψ) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv × (keyS W b) .fst ∈ᵗ Cv
    clBin n k a b h ψ e = clSame n k h ψ a b e
```

```agda
    clQu : (n k : ℕ) (a : Formula Ab (suc n)) (ψ : Formula Ab n)
         → ⟨ γ ⊨ unShapeAt C k (oneSuccAt C) ⟩♯ → cd ψ ≡ pr (# k) (cd a)
         → (keyS W ψ) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv
    clQu n k a ψ h e c∈ =
      unSuccClosed-out C k γ h (keyS W ψ) (nn n) (codeS W a) c∈ (cong (pr (# n)) e)
```

```agda
    clBq : (n k : ℕ) (t : Term Ab n) (a : Formula Ab (suc n)) (ψ : Formula Ab n)
         → ⟨ γ ⊨ binShapeAt C k (succSndAt C) ⟩♯ → cd ψ ≡ pr (# k) (pr (ct t) (cd a))
         → (keyS W ψ) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv
    clBq n k t a ψ h e c∈ =
      binSuccClosed-out C k γ h (keyS W ψ) (nn n) tS (codeS W a) c∈ (cong (pr (# n)) e)
```

```agda
      where
      pS : S
      pS = sndS (codeS W ψ) (# k) (pr (ct t) (cd a)) e
      tS : S
      tS = fstS pS (ct t) (cd a) refl
```

```agda
  pinned : ∀ {n} (ψ : Formula Ab n) → Pinned ψ
  pinned (t ∈̇ u) = atomCase _∈̇_ f0 t u refl (var i1 ∈̇ var i0) refl
    (λ env wi ti ui N0i N1i qw' qt qu q0 q1 →
      AtomBridge.atomBridge t u env wi ti ui N0i N1i qw' qt qu q0 q1 _∈̇_ (λ v x → v ∈ᵗ x)
        (var i1 ∈̇ var i0) (memAgree env) (λ δ h → h) (λ δ h → h))
```

```agda
  pinned (t ≐ u) = atomCase _≐_ f1 t u refl (var i1 ≐ var i0) refl
    (λ env wi ti ui N0i N1i qw' qt qu q0 q1 →
      AtomBridge.atomBridge t u env wi ti ui N0i N1i qw' qt qu q0 q1 _≐_ (λ v x → v ≡ x)
        (var i1 ≐ var i0) (eqAgree env) (λ δ h → h) (λ δ h → h))
  pinned {n} (a ∧̇ b) = binCase _∧̇_ _∧̇_ f2 a b refl refl (andBridge a b) (clBin n 2 a b (hcl .fst) (a ∧̇ b) refl) (pinned a) (pinned b)
```

```agda
  pinned {n} (a ∨̇ b) = binCase _∨̇_ _∨̇_ f3 a b refl refl (orBridge a b) (clBin n 3 a b (hcl .snd .fst) (a ∨̇ b) refl) (pinned a) (pinned b)
  pinned {n} (a ⇒̇ b) = binCase _⇒̇_ _⇒̇_ f4 a b refl refl (impBridge a b) (clBin n 4 a b (hcl .snd .snd .fst) (a ⇒̇ b) refl) (pinned a) (pinned b)
  pinned {n} ⊥̇ c∈ y mem = ext-unique y (SatW ⊥̇) (envSet W n) (λ z → ⟨ (z ∷ K.δ12) ⊨ ⊥̇ ⟩♯) (extB-out i0 i8 ⊥̇ K.δ12 K.rel) (botBridge n K.δ12)
    where
    module K = Case ⊥̇ f5 (nn 0) refl c∈ y mem
```

```agda
  pinned {n} (∃̇ a) = quCase ∃̇∈ ∃̇_ f6 a refl refl (exBridge a) (clQu n 6 a (∃̇ a) (hcl .snd .snd .snd .fst) refl) (pinned a)
  pinned {n} (∀̇ a) = quCase ∀̇∈ ∀̇_ f7 a refl refl (allBridge a) (clQu n 7 a (∀̇ a) (hcl .snd .snd .snd .snd .fst) refl) (pinned a)
  pinned {n} (∀̇∈ t a) = bqCase ∀̇∈ _⇒̇_ ∀̇∈ f8 t a refl refl bqAll (λ _ _ _ _ _ → refl)
    (λ env wi ti yai N0i N1i qw' qt qa q0 q1 → BqBridge.allInBridge t a env wi ti yai N0i N1i qw' qt qa q0 q1)
    (clBq n 8 t a (∀̇∈ t a) (hcl .snd .snd .snd .snd .snd .fst) refl) (pinned a)
```

```agda
  pinned {n} (∃̇∈ t a) = bqCase ∃̇∈ _∧̇_ ∃̇∈ f9 t a refl refl bqEx (λ _ _ _ _ _ → refl)
    (λ env wi ti yai N0i N1i qw' qt qa q0 q1 → BqBridge.exInBridge t a env wi ti yai N0i N1i qw' qt qa q0 q1)
    (clBq n 9 t a (∃̇∈ t a) (hcl .snd .snd .snd .snd .snd .snd) refl) (pinned a)
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (W : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
  open Bridge W
  open Match W
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module SatHoldsC {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
    (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
    (hE : ⟨ γ ⊨ towerAt E w (N f0) ⟩♯)
    (val≡ : ∀ {n} (ψ : Formula Ab n) (c yc : S) → c .fst ≡ (keyS W ψ) .fst
          → pr (c .fst) (yc .fst) ∈ᵗ (lookup T γ) .fst → yc .fst ≡ (SatW ψ) .fst)
    (decode : (c : S) → c .fst ∈ᵗ (lookup C γ) .fst → (n : ℕ) (z : V♯)
            → c .fst ≡ pr (# n) z → ∥ Σ[ ψ ∶ Formula Ab n ] (z ≡ cd ψ) ∥♯[ ℓ ])
    (tot : (c : S) → c .fst ∈ᵗ (lookup C γ) .fst
         → ∥ Σ[ yc ∶ S ] pr (c .fst) (yc .fst) ∈ᵗ (lookup T γ) .fst ∥♯[ ℓ ])
    (onc : (e : S) → e .fst ∈ᵗ (lookup T γ) .fst
         → ∥ Σ[ c ∶ S ] Σ[ yc ∶ S ] ((e .fst ≡ pr (c .fst) (yc .fst)) × c .fst ∈ᵗ (lookup C γ) .fst) ∥♯[ ℓ ])
    where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      Tv = (lookup T γ) .fst
      Cv = (lookup C γ) .fst
```

```agda
      Ev = (lookup E γ) .fst
      Wv = W .fst
      module Fr = Frame T w C E N γ tg
      module Cl = Clause T w C E N
      module R = Rel T w N
```

```agda
      Arity : (ar F : S) → Type (ℓ-suc ℓ)
      Arity ar F = ∥ Σ[ n ∶ ℕ ] ((ar .fst ≡ # n) × (F .fst ≡ (envSet W n) .fst)) ∥♯[ ℓ ]
```

```agda
      arity : (q ar F : S) → q .fst ∈ᵗ Ev → q .fst ≡ pr (ar .fst) (F .fst) → Arity ar F
      module TR = TowerRead E w (N f0) γ W qw (tg f0) hE
```

```agda
      arity q ar F q∈ eq = TR.entry-out ar F (subst (λ u → u ∈ᵗ Ev) eq q∈)
```

```agda
      total : ⟨ γ ⊨ Cl.total ⟩♯
      total = Fr.total-in tot
```

```agda
      onC : ⟨ γ ⊨ Cl.onC ⟩♯
      onC = Fr.onC-in onc
```

```agda
      record Args (k : Fin 10) : Type (ℓ-suc ℓ) where
        field
          q ar F s c p s1 r s2 e yc s3 : S
          q∈ : q .fst ∈ᵗ Ev
          eq : q .fst ≡ pr (ar .fst) (F .fst)
```

```agda
          c∈ : c .fst ∈ᵗ Cv
          ec : c .fst ≡ pr (ar .fst) (p .fst)
          ep : p .fst ≡ pr (# (toℕ k)) (r .fst)
          e∈ : e .fst ∈ᵗ Tv
          ee : e .fst ≡ pr (c .fst) (yc .fst)
```

```agda
      module Fill (k : Fin 10) (A : Args k) where
        open Args A
```

```agda
        frame : Vec S (12 + m)
        frame = yc ∷ s3 ∷ e ∷ r ∷ s2 ∷ p ∷ s1 ∷ c ∷ F ∷ ar ∷ s ∷ q ∷ γ
```

```agda
        module RR = RelRead T w N frame
```

```agda
        GoalΩ : Ω♯ ℓ
        GoalΩ = frame ⊨ R.relN (toℕ k)

        Goal : Type (ℓ-suc ℓ)
        Goal = ⟨ GoalΩ ⟩♯
```

```agda
        transfer : (n : ℕ) (ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
                 → p .fst ≡ cd ψ → {j : ℕ} (env : Vec S j) (φ : Formula S (1 + j))
                 → ExtFact ((SatW ψ) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨ φ ⟩♯)
                 → RR.Ext env φ
        transfer n ψ qa qF qp env φ ext =
```

```agda
          subst2 (λ Y F' → ExtFact Y F' (λ z → ⟨ (z ∷ env) ⊨ φ ⟩♯))
            (sym (val≡ ψ c yc (ec ∙ cong₂ pr qa qp) (subst (λ u → u ∈ᵗ Tv) ee e∈))) (sym qF) ext
```

```agda
        subVal : (n : ℕ) (a : Formula Ab n) (c₁ ya e₁ : S) → ar .fst ≡ # n
               → e₁ .fst ∈ᵗ Tv → e₁ .fst ≡ pr (c₁ .fst) (ya .fst) → c₁ .fst ≡ pr (ar .fst) (cd a)
               → ya .fst ≡ (SatW a) .fst
        subVal n a c₁ ya e₁ qa e₁∈ ee₁ e₁' =
          val≡ a c₁ ya (e₁' ∙ cong (λ v → pr v (cd a)) qa) (subst (λ u → u ∈ᵗ Tv) ee₁ e₁∈)
```

```agda
        subValS : (n : ℕ) (a : Formula Ab (suc n)) (c₁ ya e₁ ar' : S) → ar .fst ≡ # n
                → e₁ .fst ∈ᵗ Tv → e₁ .fst ≡ pr (c₁ .fst) (ya .fst) → c₁ .fst ≡ pr (ar' .fst) (cd a) → ar' .fst ≡ sucV (ar .fst)
                → ya .fst ≡ (SatW a) .fst
        subValS n a c₁ ya e₁ ar' qa e₁∈ ee₁ e₁' es =
          val≡ a c₁ ya (e₁' ∙ cong (λ v → pr v (cd a)) (es ∙ cong sucV qa)) (subst (λ u → u ∈ᵗ Tv) ee₁ e₁∈)
```

```agda
        Data : Type (ℓ-suc ℓ)
        Data = Σ[ n ∶ ℕ ] ((ar .fst ≡ # n) × ((F .fst ≡ (envSet W n) .fst)
                 × (Σ[ ψ ∶ Formula Ab n ] ((p .fst ≡ cd ψ) × MatchN (toℕ k) ψ (r .fst)))))
```

```agda
        data' : ∥ Data ∥♯[ ℓ ]
        data' = bind♯ (arity q ar F q∈ eq)
          (λ { (n , (qa , qF)) → map♯
            (λ { (ψ , qp) → n , (qa , qF , ψ , (qp , matchAt ψ (toℕ k) (r .fst) (sym qp ∙ ep))) })
            (decode c c∈ n (p .fst) (ec ∙ cong (λ v → pr v (p .fst)) qa)) })
```

```agda
        module BinFill (op : ∀ {j} → Formula S j → Formula S j → Formula S j)
          (opA : ∀ {j} → Formula Ab j → Formula Ab j → Formula Ab j)
          (bridge : ∀ {n} (a b : Formula Ab n) {j : ℕ} (env : Vec S j) (ya yb : Fin j)
                  → (lookup ya env) .fst ≡ (SatW a) .fst → (lookup yb env) .fst ≡ (SatW b) .fst
                  → ExtFact ((SatW (opA a b)) .fst) ((envSet W n) .fst)
```

```agda
                      (λ z → ⟨ (z ∷ env) ⊨ op (var i0 ∈̇ var (suc ya)) (var i0 ∈̇ var (suc yb)) ⟩♯)) where
```

```agda
          go : (n : ℕ) (a b ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
             → p .fst ≡ cd ψ → ψ ≡ opA a b → r .fst ≡ pr (cd a) (cd b) → ⟨ frame ⊨ R.binRel op ⟩♯
          go n a b ψ qa qF qp qψ qr = RR.bin-in op (λ a' b' s' c₁ ya s₁ e₁ c₂ yb s₂ e₂ er e₁∈ ee₁ e₁' e₂∈ ee₂ e₂' →
            let q' = pr-inj (sym er ∙ qr)
                ya≡ = subVal n a c₁ ya e₁ qa e₁∈ ee₁ (e₁' ∙ cong (pr (ar .fst)) (q' .fst))
```

```agda
                yb≡ = subVal n b c₂ yb e₂ qa e₂∈ ee₂ (e₂' ∙ cong (pr (ar .fst)) (q' .snd))
                env = yb ∷ c₂ ∷ s₂ ∷ e₂ ∷ ya ∷ c₁ ∷ s₁ ∷ e₁ ∷ b' ∷ a' ∷ s' ∷ frame
            in transfer n (opA a b) qa qF (qp ∙ cong cd qψ) env (R.binBody op)
                 (bridge a b env i4 i0 ya≡ yb≡))
```

```agda
        module QuFill (q' : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
          (qA : ∀ {j} → Formula Ab (suc j) → Formula Ab j)
          (bridge : ∀ {n} (a : Formula Ab (suc n)) {j : ℕ} (env : Vec S j) (wi yai : Fin j)
                  → (lookup wi env) .fst ≡ Wv → (lookup yai env) .fst ≡ (SatW a) .fst
                  → ExtFact ((SatW (qA a)) .fst) ((envSet W n) .fst)
```

```agda
                      (λ z → ⟨ (z ∷ env) ⊨ q' (var (suc wi)) (∃̇∈ (var (suc (suc yai))) (consAtL i0 i1 i2)) ⟩♯)) where
```

```agda
          go : (n : ℕ) (a : Formula Ab (suc n)) (ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
             → p .fst ≡ cd ψ → ψ ≡ qA a → r .fst ≡ cd a → ⟨ frame ⊨ R.quRel q' ⟩♯
          go n a ψ qa qF qp qψ qr = RR.qu-in q' (λ c₁ ya ar' s' s'' e' e'∈ ee₁ e₁' es →
            let ya≡ = subValS n a c₁ ya e' ar' qa e'∈ ee₁ (e₁' ∙ cong (pr (ar' .fst)) qr) es
                env = ar' ∷ s'' ∷ ya ∷ c₁ ∷ s' ∷ e' ∷ frame
```

```agda
            in transfer n (qA a) qa qF (qp ∙ cong cd qψ) env (R.quBody q')
                 (bridge a env (sh 18 w) i2 qw ya≡))
```

```agda
        module BqFill (q' : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
          (c' : ∀ {j} → Formula S j → Formula S j → Formula S j)
          (qA : ∀ {j} → Term Ab j → Formula Ab (suc j) → Formula Ab j)
          (body : ∀ {j} → Fin j → Fin j → Fin j → Fin j → Fin j → Formula S (1 + j))
          (bodyIs : ∀ {j} (wi ti yai N0i N1i : Fin j)
```

```agda
                  → body wi ti yai N0i N1i
                  ≡ q' (var (suc wi)) (c' (tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)))
                      (q' (var (suc (suc wi))) (c' (var i0 ∈̇ var i1) (∃̇∈ (var (suc (suc (suc yai)))) (consAtL i0 i1 i3))))))
          (bridge : ∀ {n} (t : Term Ab n) (a : Formula Ab (suc n)) {j : ℕ} (env : Vec S j) (wi ti yai N0i N1i : Fin j)
                  → (lookup wi env) .fst ≡ Wv → (lookup ti env) .fst ≡ ct t → (lookup yai env) .fst ≡ (SatW a) .fst
```

```agda
                  → (lookup N0i env) .fst ≡ # 0 → (lookup N1i env) .fst ≡ # 1
                  → ExtFact ((SatW (qA t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨ body wi ti yai N0i N1i ⟩♯)) where
```

```agda
          go : (n : ℕ) (t : Term Ab n) (a : Formula Ab (suc n)) (ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
             → p .fst ≡ cd ψ → ψ ≡ qA t a → r .fst ≡ pr (ct t) (cd a) → ⟨ frame ⊨ R.bqRel q' c' ⟩♯
          go n t a ψ qa qF qp qψ qr = RR.bq-in q' c' (λ t' a' s' c₁ ya ar' s₁ s'' e' er e'∈ ee₁ e₁' es →
            let q'' = pr-inj (sym er ∙ qr)
                ya≡ = subValS n a c₁ ya e' ar' qa e'∈ ee₁ (e₁' ∙ cong (pr (ar' .fst)) (q'' .snd)) es
```

```agda
                env = ar' ∷ s'' ∷ ya ∷ c₁ ∷ s₁ ∷ e' ∷ a' ∷ t' ∷ s' ∷ frame
            in transfer n (qA t a) qa qF (qp ∙ cong cd qψ) env (R.bqBody q' c')
                   (subst (λ φ → ExtFact ((SatW (qA t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨ φ ⟩♯))
                     (bodyIs (sh 21 w) i7 i2 (sh 21 (N f0)) (sh 21 (N f1)))
                     (bridge t a env (sh 21 w) i7 i2 (sh 21 (N f0)) (sh 21 (N f1)) qw (q'' .fst) ya≡ (tg f0) (tg f1))))
```

```agda
        module AtomFill (opA : ∀ {j} → Term Ab j → Term Ab j → Formula Ab j) (rel : Formula S (18 + m))
          (bridge : ∀ {n} (t u : Term Ab n) (env : Vec S (15 + m)) (wi ti ui N0i N1i : Fin (15 + m))
                  → (lookup wi env) .fst ≡ Wv → (lookup ti env) .fst ≡ ct t → (lookup ui env) .fst ≡ ct u
                  → (lookup N0i env) .fst ≡ # 0 → (lookup N1i env) .fst ≡ # 1
                  → ExtFact ((SatW (opA t u)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨ atomEx wi ti ui N0i N1i rel ⟩♯)) where
```

```agda
          go : (n : ℕ) (t u : Term Ab n) (ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
             → p .fst ≡ cd ψ → ψ ≡ opA t u → r .fst ≡ pr (ct t) (ct u) → ⟨ frame ⊨ R.atomRel rel ⟩♯
          go n t u ψ qa qF qp qψ qr = RR.atom-in rel (λ t' u' s' er →
            let q' = pr-inj (sym er ∙ qr)
                env = u' ∷ t' ∷ s' ∷ frame
```

```agda
            in transfer n (opA t u) qa qF (qp ∙ cong cd qψ) env (R.atomBody rel)
                   (bridge t u env (sh 15 w) i1 i0 (sh 15 (N f0)) (sh 15 (N f1)) qw (q' .fst) (q' .snd) (tg f0) (tg f1)))
```

```agda
        botGo : (n : ℕ) (ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
              → p .fst ≡ cd ψ → ψ ≡ ⊥̇ → ⟨ frame ⊨ R.botRel ⟩♯
        botGo n ψ qa qF qp qψ = extB-in i0 i8 ⊥̇ frame
          (transfer n ⊥̇ qa qF (qp ∙ cong cd qψ) frame ⊥̇ (botBridge n frame))
```

```agda
      fill : (k : Fin 10) (A : Args k) → Fill.Data k A → Fill.Goal k A
      fill f0 A (n , (qa , qF , ψ , (qp , (t , u , (qψ , qr))))) =
        Fill.AtomFill.go f0 A _∈̇_ (var i1 ∈̇ var i0)
          (λ t u env wi ti ui N0i N1i qw' qt qu q0 q1 →
            AtomBridge.atomBridge t u env wi ti ui N0i N1i qw' qt qu q0 q1 _∈̇_ (λ v x → v ∈ᵗ x)
```

```agda
              (var i1 ∈̇ var i0) (λ z v x → (λ h → h) , (λ h → h)) (λ δ h → h) (λ δ h → h))
          n t u ψ qa qF qp qψ qr
      fill f1 A (n , (qa , qF , ψ , (qp , (t , u , (qψ , qr))))) =
        Fill.AtomFill.go f1 A _≐_ (var i1 ≐ var i0)
          (λ t u env wi ti ui N0i N1i qw' qt qu q0 q1 →
```

```agda
            AtomBridge.atomBridge t u env wi ti ui N0i N1i qw' qt qu q0 q1 _≐_ (λ v x → v ≡ x)
              (var i1 ≐ var i0) (λ z v x → (λ h → h) , (λ h → h)) (λ δ h → h) (λ δ h → h))
          n t u ψ qa qF qp qψ qr
      fill f2 A (n , (qa , qF , ψ , (qp , (a , b , (qψ , qr))))) = Fill.BinFill.go f2 A _∧̇_ _∧̇_ andBridge n a b ψ qa qF qp qψ qr
      fill f3 A (n , (qa , qF , ψ , (qp , (a , b , (qψ , qr))))) = Fill.BinFill.go f3 A _∨̇_ _∨̇_ orBridge n a b ψ qa qF qp qψ qr
```

```agda
      fill f4 A (n , (qa , qF , ψ , (qp , (a , b , (qψ , qr))))) = Fill.BinFill.go f4 A _⇒̇_ _⇒̇_ impBridge n a b ψ qa qF qp qψ qr
      fill f5 A (n , (qa , qF , ψ , (qp , (qψ , qr)))) = Fill.botGo f5 A n ψ qa qF qp qψ
      fill f6 A (n , (qa , qF , ψ , (qp , (a , (qψ , qr))))) = Fill.QuFill.go f6 A ∃̇∈ ∃̇_ exBridge n a ψ qa qF qp qψ qr
      fill f7 A (n , (qa , qF , ψ , (qp , (a , (qψ , qr))))) = Fill.QuFill.go f7 A ∀̇∈ ∀̇_ allBridge n a ψ qa qF qp qψ qr
      fill f8 A (n , (qa , qF , ψ , (qp , (t , a , (qψ , qr))))) =
```

```agda
        Fill.BqFill.go f8 A ∀̇∈ _⇒̇_ ∀̇∈ bqAll (λ _ _ _ _ _ → refl)
          (λ t a env wi ti yai N0i N1i qw' qt qa' q0 q1 → BqBridge.allInBridge t a env wi ti yai N0i N1i qw' qt qa' q0 q1)
          n t a ψ qa qF qp qψ qr
      fill f9 A (n , (qa , qF , ψ , (qp , (t , a , (qψ , qr))))) =
        Fill.BqFill.go f9 A ∃̇∈ _∧̇_ ∃̇∈ bqEx (λ _ _ _ _ _ → refl)
```

```agda
          (λ t a env wi ti yai N0i N1i qw' qt qa' q0 q1 → BqBridge.exInBridge t a env wi ti yai N0i N1i qw' qt qa' q0 q1)
          n t a ψ qa qF qp qψ qr
```

```agda
      clause : (k : Fin 10) → ⟨ γ ⊨ Cl.clause k ⟩♯
      clause k = Fr.clause-in k (λ q ar F s c p s1 r s2 e yc s3 q∈ eq c∈ ec ep e∈ ee →
        let A : Args k
            A = record { q = q ; ar = ar ; F = F ; s = s ; c = c ; p = p ; s1 = s1 ; r = r ; s2 = s2 ; e = e ; yc = yc ; s3 = s3
                       ; q∈ = q∈ ; eq = eq ; c∈ = c∈ ; ec = ec ; ep = ep ; e∈ = e∈ ; ee = ee }
```

```agda
        in recΩ (Fill.GoalΩ k A) (fill k A) (Fill.data' k A))
```

```agda
      ten : ⟨ γ ⊨ Cl.ten ⟩♯
      ten = bigAnd-in γ 9 Cl.clause clause
```

```agda
    holds : ⟨ γ ⊨ tableAt T w C E N ⟩♯
    holds = total , (onC , ten)
```
</div>
</details>

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (W : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
  open Bridge W
```

```agda
  slotAb : ∀ {n} (ψ : Formula Ab n) (x : V♯)
         → x ∈ᵗ (slot W (toS ψ)) .fst
         → ∥ Σ[ m ∶ ℕ ] Σ[ χ ∶ Formula Ab m ] (x ≡ (keyS W χ) .fst) ∥♯[ ℓ ]
  slotAb ψ x h = map♯
    (λ { (m , χ , e , _) → m , χ , (e ∙ sym (keyBridge W χ)) })
```

```agda
    (tree-inv key key ψ x (subst (λ y → x ∈ᵗ y .fst) (mapped ψ) h))
    where
    key : ∀ {n} → Formula Ab n → S
    key χ = keyʟ (toS χ)
```

```agda
    mapped : ∀ {n} (χ : Formula Ab n) → slot W (toS χ) ≡ tree key χ
    mapped (t ∈̇ u) = refl
    mapped (t ≐ u) = refl
    mapped ⊥̇ = refl
    mapped χ@(a ∧̇ b) = cong (cupʟ (sglʟ (key χ))) (cong₂ cupʟ (mapped a) (mapped b))
```

```agda
    mapped χ@(a ∨̇ b) = cong (cupʟ (sglʟ (key χ))) (cong₂ cupʟ (mapped a) (mapped b))
    mapped χ@(a ⇒̇ b) = cong (cupʟ (sglʟ (key χ))) (cong₂ cupʟ (mapped a) (mapped b))
    mapped χ@(∃̇ a) = cong (cupʟ (sglʟ (key χ))) (mapped a)
    mapped χ@(∀̇ a) = cong (cupʟ (sglʟ (key χ))) (mapped a)
    mapped χ@(∀̇∈ t a) = cong (cupʟ (sglʟ (key χ))) (mapped a)
```

```agda
    mapped χ@(∃̇∈ t a) = cong (cupʟ (sglʟ (key χ))) (mapped a)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module SlotHolds {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
    (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
    (hE : ⟨ γ ⊨ towerAt E w (N f0) ⟩♯) {n0 : ℕ} (ψ0 : Formula Ab n0)
    (qT : (lookup T γ) .fst ≡ (satTable W (toS ψ0)) .fst)
    (qC : (lookup C γ) .fst ≡ (slot W (toS ψ0)) .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      Tv = (lookup T γ) .fst
      Cv = (lookup C γ) .fst
```

```agda
      val≡ : ∀ {n} (ψ : Formula Ab n) (c yc : S) → c .fst ≡ (keyS W ψ) .fst
           → pr (c .fst) (yc .fst) ∈ᵗ Tv → yc .fst ≡ (SatW ψ) .fst
      val≡ ψ c yc qc h = entry-out W (toS ψ0) (toS ψ) (yc .fst)
        (subst2 (λ u v → pr u (yc .fst) ∈ᵗ v) (qc ∙ keyBridge W ψ) qT h)
```

```agda
      decode : (c : S) → c .fst ∈ᵗ Cv → (n : ℕ) (z : V♯)
             → c .fst ≡ pr (# n) z → ∥ Σ[ ψ ∶ Formula Ab n ] (z ≡ cd ψ) ∥♯[ ℓ ]
      decode c c∈ n z e = map♯
        (λ { (n₁ , ψ₁ , e₁) →
          let q = pr-inj (sym e₁ ∙ e)
```

```agda
              nq = #-inj′ (q .fst)
          in subst (Formula Ab) nq ψ₁ , (sym (q .snd) ∙ sym (cd-subst nq ψ₁)) })
        (slotAb ψ0 (c .fst) (subst (λ u → c .fst ∈ᵗ u) qC c∈))
```

```agda
      tot : (c : S) → c .fst ∈ᵗ Cv → ∥ Σ[ yc ∶ S ] pr (c .fst) (yc .fst) ∈ᵗ Tv ∥♯[ ℓ ]
      tot c c∈ = map♯
        (λ { (y , h) → y , subst (λ u → pr (c .fst) (y .fst) ∈ᵗ u) (sym qT) h })
        (slotTotal W (toS ψ0) (c .fst) (subst (λ u → c .fst ∈ᵗ u) qC c∈))
```

```agda
      onc : (e : S) → e .fst ∈ᵗ Tv
          → ∥ Σ[ c ∶ S ] Σ[ yc ∶ S ] ((e .fst ≡ pr (c .fst) (yc .fst)) × c .fst ∈ᵗ Cv) ∥♯[ ℓ ]
      onc e e∈ = map♯
        (λ { (m , χ , (q , _)) →
          let ee = q ∙ prʟ-fst (keyʟ χ) (Sat W χ)
```

```agda
          in keyʟ χ , Sat W χ , (ee , subst (λ u → (keyʟ χ) .fst ∈ᵗ u) (sym qC)
               (inSlot W (toS ψ0) ((keyʟ χ) .fst) ((Sat W χ) .fst)
                 (subst2 (λ u v → u ∈ᵗ v) ee qT e∈))) })
        (ent-slot W (toS ψ0) (e .fst) (subst (λ u → e .fst ∈ᵗ u) qT e∈))
```

```agda
      module SH = SatHoldsC W T w C E N γ qw tg hE val≡ decode tot onc
```

```agda
    holds : ⟨ γ ⊨ tableAt T w C E N ⟩♯
    holds = SH.holds
```
</div>
</details>

</div>
</details>

