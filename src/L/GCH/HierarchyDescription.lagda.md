```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# A Δ₀ description of the constructible hierarchy
<!--zh-->
# 可构造层级的 Δ₀ 描述
<!--ja-->
# 構成可能階層の Δ₀ 記述
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter writes the relation that a set is the constructible stage at a given ordinal as a bounded formula (`stageFo`{.Agda}), using a third set as a common bound for all auxiliary witnesses, and proves it sound (`stage-sound`{.Agda}) and, inside adequate stages, complete (`stage-complete`{.Agda}). Elementarity transports formulas but not the operation `Lset`{.Agda}, so condensation needs this description. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把「某集合是给定序数处的可构造[层]{.term-ref #stage}」这一关系写成有界公式 (`stageFo`{.Agda})，以第三个集合作为全部辅助见证的公共界，并证明该公式可靠 (`stage-sound`{.Agda})，且在充分层内完备 (`stage-complete`{.Agda})。初等性搬运的是公式，而不是运算 `Lset`{.Agda}，所以凝聚需要这一描述。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、ある集合が与えられた順序数における構成可能段階であるという関係を有界論理式で書き (`stageFo`{.Agda})、第三の集合をすべての補助的な証人に共通する上界として用い、この論理式が健全であること (`stage-sound`{.Agda}) と、十分な段階の内部では完全であること (`stage-complete`{.Agda}) を証明する。初等性が移すのは論理式であって演算 `Lset`{.Agda} ではないので、凝縮にはこの記述が必要である。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.HierarchyDescription {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( isNull; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; recΩ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ⊤̇; ⊥̇; ∃̇∈; ∀̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀; δ-∧; δ-∃∈ )
open import FOL.Manipulation.ConstantOccurrences using ( countFo )
open import FOL.Manipulation.ConstantMapping using ( embed )
open import FOL.Manipulation.Relabelling using ( embed-⊨; mapΔ₀ )
import FOL.Absoluteness
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; trunc; sep; ∈-induction; extensionality )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∅; ∅-empty; #_; sucV; ω )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using
  ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-in; Lset-out; Lset-mono; 𝒟ₒ )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( mem-ord; suc-ord; #∈ω )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( LsetS; Lset-suc )
open import L.Axioms.Numerals {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( numeralL-fst )
open import L.Coding.Expressions {ℓ} Ω♯⁺r using
  ( sucAtL; sh; i0; i1; i2; i3; i8 )
open import L.Coding.NumeralBound {ℓ} Ω♯⁺r using ( module Bound )
open import L.Coding.CodeSet {ℓ} Ω♯⁺r using ( AllCodes )
open import L.Coding.Model {ℓ} Ω♯⁺r using ( container )
open import L.Coding.Quantification {ℓ} Ω♯⁺r using
  ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; down; suc-out; suc-in; sndEx; sndAll; bothAll; sndEx-out; sndAll-in; bothAll-in; fillSnd; useSnd; useBoth; sndS )
open import L.Coding.CodeDomain {ℓ} Ω♯⁺r using ( Tags; shN )
open import L.Coding.EnvironmentTower {ℓ} Ω♯⁺r using ( nn; module Tower )
open import L.Hierarchy {ℓ} Ω♯⁺r using ( hierL-spec; IsHier; hier-out; hier-in; Values; Entries )
open import L.GCH.SkolemHull {ℓ} Ω♯⁺r using ( module Cnt; erase-Δ₀; isOrd-at-p; Δ₀-isOrd-at-p; _⊨ₚ_ )
open import L.Coding.SatisfactionGraphSet {ℓ} Ω♯⁺r using ( module SatGraph )
open import L.GCH.SatisfactionDescription {ℓ} Ω♯⁺r using ( satAt; sat-complete )
open import L.GCH.DefinablePowerSetDescription {ℓ} Ω♯⁺r using ( defAt; def-sound; def-complete )
open import L.GCH.AdequateStages {ℓ} Ω♯⁺r using ( Adequate; module Adequate; module At; Lset∈suc )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_; abs₀ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
module SemV = FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
```

```agda
open import Cubical.Data.FinData using ( weakenFin )
```

```agda
defIn : ∀ {k} → Fin k → Fin k → (Fin 10 → Fin k) → Formula S (4 + k) → Formula S k
defIn w z N body =
  ∃̇∈ (var z) (∃̇∈ (var (sh 1 z)) (∃̇∈ (var (sh 2 z)) (∃̇∈ (var (sh 3 z))
    (satAt i3 (sh 4 w) i2 i1 (shN 4 N) ∧̇ (defAt i0 (sh 4 w) i3 i2 (shN 4 N) ∧̇ body)))))
```

```agda
intoAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
intoAt v b f z N =
  ∀̇∈ (var v) (∃̇∈ (var (sh 1 b)) (∃̇∈ (var (sh 2 f))
    (sndEx i0 i1 (defIn i0 (sh 5 z) (shN 5 N) (var i8 ∈̇ var i0)))))
```

```agda
overAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
overAt v b f z N =
  ∀̇∈ (var b) (∀̇∈ (var (sh 1 f))
    (sndAll i0 i1 (defIn i0 (sh 4 z) (shN 4 N) (∀̇∈ (var i0) (var i0 ∈̇ var (sh 9 v))))))
```

```agda
stepAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
stepAt v b f z N = intoAt v b f z N ∧̇ overAt v b f z N
```

```agda
approxAt : ∀ {m} → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
approxAt f b z N =
    ∀̇∈ (var b) (∃̇∈ (var (sh 1 f)) (sndEx i0 i1 ⊤̇))
  ∧̇ ∀̇∈ (var f) (bothAll i0 (stepAt i0 i1 (sh 4 f) (sh 4 z) (shN 4 N)))
```

```agda
hierAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
hierAt a p f z N = approxAt f p z N ∧̇ stepAt a p f z N
```

```agda
pins : ∀ {m} → (Fin 10 → Fin m) → Formula S m
pins N =
    ∀̇∈ (var (N f0)) ⊥̇
  ∧̇ ( sucAtL (N f0) (N f1) ∧̇ ( sucAtL (N f1) (N f2) ∧̇ ( sucAtL (N f2) (N f3)
  ∧̇ ( sucAtL (N f3) (N f4) ∧̇ ( sucAtL (N f4) (N f5) ∧̇ ( sucAtL (N f5) (N f6)
```

```agda
  ∧̇ ( sucAtL (N f6) (N f7) ∧̇ ( sucAtL (N f7) (N f8) ∧̇ sucAtL (N f8) (N f9) ))))))))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PinsRead {m : ℕ} (N : Fin 10 → Fin m) (γ : Vec S m) where
```
</summary>
<div class="submodule-fold-content">

```agda
  pins-out : ⟨ γ ⊨ pins N ⟩♯ → Tags γ N
  pins-out (h0 , hs) = go
    where
    q0 : (lookup (N f0) γ) .fst ≡ # 0
    q0 = extensionality ((lookup (N f0) γ) .fst) ∅
      (λ y y∈ → ⊥*-rec (h0 (down (lookup (N f0) γ) y y∈) y∈))
      (λ y y∈ → ⊥₀-rec (∅-empty y y∈))
```

```agda
    up : (i j : Fin m) (k : ℕ) → ⟨ γ ⊨ sucAtL i j ⟩♯ → (lookup i γ) .fst ≡ # k
       → (lookup j γ) .fst ≡ # (suc k)
    up i j k h q = suc-out i j γ h ∙ cong sucV q
```

```agda
    q1 = up (N f0) (N f1) 0 (hs .fst) q0
    q2 = up (N f1) (N f2) 1 (hs .snd .fst) q1
    q3 = up (N f2) (N f3) 2 (hs .snd .snd .fst) q2
    q4 = up (N f3) (N f4) 3 (hs .snd .snd .snd .fst) q3
    q5 = up (N f4) (N f5) 4 (hs .snd .snd .snd .snd .fst) q4
```

```agda
    q6 = up (N f5) (N f6) 5 (hs .snd .snd .snd .snd .snd .fst) q5
    q7 = up (N f6) (N f7) 6 (hs .snd .snd .snd .snd .snd .snd .fst) q6
    q8 = up (N f7) (N f8) 7 (hs .snd .snd .snd .snd .snd .snd .snd .fst) q7
    q9 = up (N f8) (N f9) 8 (hs .snd .snd .snd .snd .snd .snd .snd .snd) q8
```

```agda
    go : Tags γ N
    go zero = q0
    go (suc zero) = q1
    go (suc (suc zero)) = q2
    go (suc (suc (suc zero))) = q3
```

```agda
    go (suc (suc (suc (suc zero)))) = q4
    go (suc (suc (suc (suc (suc zero))))) = q5
    go (suc (suc (suc (suc (suc (suc zero)))))) = q6
    go (suc (suc (suc (suc (suc (suc (suc zero))))))) = q7
    go (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = q8
```

```agda
    go (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = q9
```

```agda
  pins-in : Tags γ N → ⟨ γ ⊨ pins N ⟩♯
  pins-in tg =
      (λ x x∈ → ⊥₀-rec (∅-empty (x .fst) (subst (λ u → x .fst ∈ᵗ u) (tg f0) x∈)))
    , ( st f0 f1 refl , ( st f1 f2 refl , ( st f2 f3 refl , ( st f3 f4 refl , ( st f4 f5 refl , ( st f5 f6 refl
    , ( st f6 f7 refl , ( st f7 f8 refl , st f8 f9 refl ))))))))
    where
    st : (j k : Fin 10) → # (toℕ k) ≡ sucV (# (toℕ j)) → ⟨ γ ⊨ sucAtL (N j) (N k) ⟩♯
    st j k e = suc-in (N j) (N k) γ (tg k ∙ e ∙ cong sucV (sym (tg j)))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module DefInRead {k : ℕ} (w z : Fin k) (N : Fin 10 → Fin k) (body : Formula S (4 + k))
  (δ : Vec S k) (tg : Tags δ N) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Wv = (lookup w δ) .fst
    Zv = (lookup z δ) .fst
```

```agda
  δ4 : (T C E d : S) → Vec S (4 + k)
  δ4 T C E d = d ∷ E ∷ C ∷ T ∷ δ
```

```agda
  defIn-out : ⟨ δ ⊨ defIn w z N body ⟩♯
            → ∥ Σ[ T ∶ S ] Σ[ C ∶ S ] Σ[ E ∶ S ] Σ[ d ∶ S ]
                (d .fst ∈ᵗ Zv × ((d .fst ≡ 𝒟ₒ Wv) × ⟨ δ4 T C E d ⊨ body ⟩♯)) ∥♯[ ℓ ]
  defIn-out h = bind♯ h (λ { (T , (T∈ , h1)) → bind♯ h1 (λ { (C , (C∈ , h2)) →
    bind♯ h2 (λ { (E , (E∈ , h3)) → map♯ (λ { (d , (d∈ , (hs , (hd , hb)))) →
      T , C , E , d , ( d∈ , ( def-sound i0 (sh 4 w) i3 i2 i1 (shN 4 N) (δ4 T C E d) (lookup w δ) refl tg hs hd
                             , hb )) })
      h3 }) }) })
```

```agda
  defIn-in : (W : S) → Wv ≡ W .fst → (T C E d : S)
           → T .fst ∈ᵗ Zv → C .fst ∈ᵗ Zv → E .fst ∈ᵗ Zv → d .fst ∈ᵗ Zv
           → T .fst ≡ (SatGraph.pairs W) .fst → C .fst ≡ (AllCodes W) .fst → E .fst ≡ (Tower.tower W) .fst
           → d .fst ≡ 𝒟ₒ (W .fst) → ⟨ δ4 T C E d ⊨ body ⟩♯ → ⟨ δ ⊨ defIn w z N body ⟩♯
  defIn-in W qw T C E d T∈ C∈ E∈ d∈ qT qC qE qd hb =
    ∣ T , ( T∈ , ∣ C , ( C∈ , ∣ E , ( E∈ , ∣ d , ( d∈ , ( hs
      , ( def-complete i0 (sh 4 w) i3 i2 i1 (shN 4 N) (δ4 T C E d) W qw tg hs qd , hb ))) ∣♯ ) ∣♯ ) ∣♯ ) ∣♯
    where
    hs : ⟨ δ4 T C E d ⊨ satAt i3 (sh 4 w) i2 i1 (shN 4 N) ⟩♯
    hs = sat-complete i3 (sh 4 w) i2 i1 (shN 4 N) (δ4 T C E d) W qw qT qC qE tg
```

</div>
</details>

```agda
Supply : (Zv c : V♯) → IsOrd c → Type (ℓ-suc ℓ)
Supply Zv c oc =
    (SatGraph.pairs (LsetS c oc)) .fst ∈ᵗ Zv
  × ( (AllCodes (LsetS c oc)) .fst ∈ᵗ Zv
  × ( (Tower.tower (LsetS c oc)) .fst ∈ᵗ Zv
  × Lset (sucV c) ∈ᵗ Zv ))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module StepRead {m : ℕ} (v b f z : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Vv = (lookup v γ) .fst
    Bv = (lookup b γ) .fst
    Fv = (lookup f γ) .fst
    Zv = (lookup z γ) .fst
```

```agda
    intoBody : Formula S (5 + m)
    intoBody = defIn i0 (sh 5 z) (shN 5 N) (var i8 ∈̇ var i0)
```

```agda
    overBody : Formula S (4 + m)
    overBody = defIn i0 (sh 4 z) (shN 4 N) (∀̇∈ (var i0) (var i0 ∈̇ var (sh 9 v)))
```

```agda
  step-out : ⟨ γ ⊨ stepAt v b f z N ⟩♯ → Values (lookup f γ) Bv → Entries (lookup f γ) Bv → Vv ≡ Lset Bv
  step-out (hi , ho) vals ents = extensionality Vv (Lset Bv) fwd bwd
    where
    fwd : (x : V♯) → x ∈ᵗ Vv → x ∈ᵗ Lset Bv
    fwd x x∈ = recΩ (x ∈ Lset Bv) (λ { (c , (c∈ , h1)) → recΩ (x ∈ Lset Bv)
      (λ { (q , (q∈ , h2)) → recΩ (x ∈ Lset Bv) (λ { (w , s , (eq , h3)) →
        recΩ (x ∈ Lset Bv) (λ { (T , C , E , d , (d∈ , (qd , hx))) →
          Lset-in Bv (c .fst) x c∈
            (subst (λ u → x ∈ᵗ u)
              (qd ∙ cong 𝒟ₒ (vals c w c∈ (subst (λ u → u ∈ᵗ Fv) eq q∈))) hx) })
        (DefInRead.defIn-out i0 (sh 5 z) (shN 5 N) (var i8 ∈̇ var i0) (w ∷ s ∷ q ∷ c ∷ xS ∷ γ) tg h3) })
        (sndEx-out i0 i1 intoBody (q ∷ c ∷ xS ∷ γ) h2) })
      h1 })
      (hi xS x∈)
      where
      xS : S
      xS = down (lookup v γ) x x∈
```

```agda
    bwd : (x : V♯) → x ∈ᵗ Lset Bv → x ∈ᵗ Vv
    bwd x x∈ = recΩ (x ∈ Vv) put (Lset-out Bv x x∈)
      where
      put : Σ[ δ ∶ V♯ ] (δ ∈ᵗ Bv × x ∈ᵗ 𝒟ₒ (Lset δ)) → x ∈ᵗ Vv
      put (δ , (δ∈ , xD)) = recΩ (x ∈ Vv)
        (λ { (T , C , E , d , (d∈ , (qd , hsub))) →
          hsub (down d x (subst (λ u → x ∈ᵗ u) (sym qd) xD)) (subst (λ u → x ∈ᵗ u) (sym qd) xD) })
        (DefInRead.defIn-out i0 (sh 4 z) (shN 4 N) (∀̇∈ (var i0) (var i0 ∈̇ var (sh 9 v)))
          (w ∷ container q c w refl .fst ∷ q ∷ c ∷ γ) tg
          (useSnd i0 (q ∷ c ∷ γ) c w refl overBody i1 refl (ho c δ∈ q (ents c δ∈))))
        where
        c : S
        c = down (lookup b γ) δ δ∈
        q : S
        q = down (lookup f γ) (pr δ (Lset δ)) (ents c δ∈)
        w : S
        w = sndS q δ (Lset δ) refl
```

```agda
  step-in : (ob : IsOrd Bv) → Vv ≡ Lset Bv → Values (lookup f γ) Bv → Entries (lookup f γ) Bv
          → ((c : V♯) (oc : IsOrd c) → c ∈ᵗ Bv → Supply Zv c oc)
          → ⟨ γ ⊨ stepAt v b f z N ⟩♯
  step-in ob vq vals ents sup = into , over
    where
    into : ⟨ γ ⊨ intoAt v b f z N ⟩♯
    into x x∈ = recΩ ((x ∷ γ) ⊨ ∃̇∈ (var (sh 1 b)) (∃̇∈ (var (sh 2 f)) (sndEx i0 i1 intoBody))) put
                  (Lset-out Bv (x .fst) (subst (λ u → x .fst ∈ᵗ u) vq x∈))
      where
      put : Σ[ δ ∶ V♯ ] (δ ∈ᵗ Bv × x .fst ∈ᵗ 𝒟ₒ (Lset δ))
          → ⟨ (x ∷ γ) ⊨ ∃̇∈ (var (sh 1 b)) (∃̇∈ (var (sh 2 f)) (sndEx i0 i1 intoBody)) ⟩♯
      put (δ , (δ∈ , xD)) =
        ∣ c , ( δ∈ , ∣ q , ( ents c δ∈ , fillSnd i0 (q ∷ c ∷ x ∷ γ) c w refl intoBody hb i1 refl ) ∣♯ ) ∣♯
        where
        oδ : IsOrd δ
        oδ = mem-ord {A = Bv} ob δ δ∈
        c : S
        c = down (lookup b γ) δ δ∈
        q : S
        q = down (lookup f γ) (pr δ (Lset δ)) (ents c δ∈)
        w : S
        w = LsetS δ oδ
        s = sup δ oδ δ∈
        hb : ⟨ (w ∷ container q c w refl .fst ∷ q ∷ c ∷ x ∷ γ) ⊨ intoBody ⟩♯
        hb = DefInRead.defIn-in i0 (sh 5 z) (shN 5 N) (var i8 ∈̇ var i0)
               (w ∷ container q c w refl .fst ∷ q ∷ c ∷ x ∷ γ) tg w refl
               (SatGraph.pairs w) (AllCodes w) (Tower.tower w) (LsetS (sucV δ) (suc-ord oδ))
               (s .fst) (s .snd .fst) (s .snd .snd .fst) (s .snd .snd .snd) refl refl refl (Lset-suc δ)
               (subst (λ u → x .fst ∈ᵗ u) (sym (Lset-suc δ)) xD)
```

```agda
    over : ⟨ γ ⊨ overAt v b f z N ⟩♯
    over c c∈ q q∈ = sndAll-in i0 i1 overBody (q ∷ c ∷ γ) (λ w s s∈ w∈ e →
      let wq : w .fst ≡ Lset (c .fst)
          wq = vals c w c∈ (subst (λ u → u ∈ᵗ Fv) e q∈)
          oc : IsOrd (c .fst)
          oc = mem-ord {A = Bv} ob (c .fst) c∈
          W : S
          W = LsetS (c .fst) oc
          s' = sup (c .fst) oc c∈
      in DefInRead.defIn-in i0 (sh 4 z) (shN 4 N) (∀̇∈ (var i0) (var i0 ∈̇ var (sh 9 v)))
           (w ∷ s ∷ q ∷ c ∷ γ) tg W wq
           (SatGraph.pairs W) (AllCodes W) (Tower.tower W) (LsetS (sucV (c .fst)) (suc-ord oc))
           (s' .fst) (s' .snd .fst) (s' .snd .snd .fst) (s' .snd .snd .snd) refl refl refl (Lset-suc (c .fst))
           (λ y y∈d → subst (λ u → y .fst ∈ᵗ u) (sym vq)
             (Lset-in Bv (c .fst) (y .fst) c∈ (subst (λ u → y .fst ∈ᵗ u) (Lset-suc (c .fst)) y∈d))))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ApproxRead {m : ℕ} (f b z : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Fv = (lookup f γ) .fst
    Bv = (lookup b γ) .fst
    Zv = (lookup z γ) .fst
```

```agda
    stepBody : Formula S (4 + m)
    stepBody = stepAt i0 i1 (sh 4 f) (sh 4 z) (shN 4 N)
```

```agda
  approx-out : ⟨ γ ⊨ approxAt f b z N ⟩♯ → IsOrd Bv → Values (lookup f γ) Bv × Entries (lookup f γ) Bv
  approx-out (hd , hs) ob = vals , ents
    where
    P : V♯ → hProp (ℓ-suc ℓ)
    P c = (c ∈ᵗ Bv → (w : S) → pr c (w .fst) ∈ᵗ Fv → w .fst ≡ Lset c)
        , isPropΠ λ _ → isPropΠ λ w → isPropΠ λ _ → trunc (w .fst) (Lset c)

    nP : (c : V♯) → isNull ℓ (P c)
    nP c Q d g c∈ w rec = sep Q d (w .fst) (Lset c) (λ p → g p c∈ w rec)
```

```agda
    entryOf : (c : S) → c .fst ∈ᵗ Bv → ∥ Σ[ w ∶ S ] pr (c .fst) (w .fst) ∈ᵗ Fv ∥♯[ ℓ ]
    entryOf c c∈ = bind♯ (hd c c∈)
      (λ { (q , (q∈ , h)) → map♯ (λ { (w , s , (e , _)) → w , subst (λ u → u ∈ᵗ Fv) e q∈ })
                              (sndEx-out i0 i1 ⊤̇ (q ∷ c ∷ γ) h) })
```

```agda
    step : (c : V♯) → ((y : V♯) → y ∈ᵗ c → ⟨ P y ⟩) → ⟨ P c ⟩
    step c IH c∈ w rec =
      StepRead.step-out i0 i1 (sh 4 f) (sh 4 z) (shN 4 N) env tg
        (useBoth i0 (q ∷ γ) cS w refl stepBody (hs q rec)) vals' ents'
      where
      cS : S
      cS = down (lookup b γ) c c∈
      q : S
      q = down (lookup f γ) (pr c (w .fst)) rec
      env : Vec S (4 + m)
      env = w ∷ cS ∷ container q cS w refl .fst ∷ q ∷ γ
      in' : (y : S) → y .fst ∈ᵗ c → y .fst ∈ᵗ Bv
      in' y y∈ = ob .fst {x = c} {y = y .fst} y∈ c∈
      vals' : Values (lookup f γ) c
      vals' y w' y∈ rec' = IH (y .fst) y∈ (in' y y∈) w' rec'
      ents' : Entries (lookup f γ) c
      ents' y y∈ = recΩ (pr (y .fst) (Lset (y .fst)) ∈ Fv)
        (λ { (w' , rec') → subst (λ u → pr (y .fst) u ∈ᵗ Fv) (IH (y .fst) y∈ (in' y y∈) w' rec') rec' })
        (entryOf y (in' y y∈))
```

```agda
    vals : Values (lookup f γ) Bv
    vals c w c∈ rec = ∈-induction P nP step (c .fst) c∈ w rec
```

```agda
    ents : Entries (lookup f γ) Bv
    ents c c∈ = recΩ (pr (c .fst) (Lset (c .fst)) ∈ Fv)
      (λ { (w , rec) → subst (λ u → pr (c .fst) u ∈ᵗ Fv) (vals c w c∈ rec) rec })
      (entryOf c c∈)
```

```agda
  approx-in : (ob : IsOrd Bv) → IsHier Bv (lookup f γ)
            → ((c : V♯) (oc : IsOrd c) → c ∈ᵗ Bv → Supply Zv c oc)
            → ⟨ γ ⊨ approxAt f b z N ⟩♯
  approx-in ob sp sup = dom , steps
    where
    hout : (c w : S) → pr (c .fst) (w .fst) ∈ᵗ Fv → c .fst ∈ᵗ Bv × (w .fst ≡ Lset (c .fst))
    hout = hier-out Bv ob (lookup f γ) sp
    hin : (c : S) → c .fst ∈ᵗ Bv → pr (c .fst) (Lset (c .fst)) ∈ᵗ Fv
    hin = hier-in Bv ob (lookup f γ) sp
```

```agda
    dom : ⟨ γ ⊨ ∀̇∈ (var b) (∃̇∈ (var (sh 1 f)) (sndEx i0 i1 ⊤̇)) ⟩♯
    dom c c∈ = ∣ q , ( hin c c∈ , fillSnd i0 (q ∷ c ∷ γ) c w refl ⊤̇ (λ z → z) i1 refl ) ∣♯
      where
      w : S
      w = LsetS (c .fst) (mem-ord {A = Bv} ob (c .fst) c∈)
      q : S
      q = down (lookup f γ) (pr (c .fst) (Lset (c .fst))) (hin c c∈)
```

```agda
    steps : ⟨ γ ⊨ ∀̇∈ (var f) (bothAll i0 stepBody) ⟩♯
    steps q q∈ = bothAll-in i0 stepBody (q ∷ γ) (λ c w s s∈ c∈s w∈s e →
      let rec : pr (c .fst) (w .fst) ∈ᵗ Fv
          rec = subst (λ u → u ∈ᵗ Fv) e q∈
          c∈ : c .fst ∈ᵗ Bv
          c∈ = hout c w rec .fst
          oc : IsOrd (c .fst)
          oc = mem-ord {A = Bv} ob (c .fst) c∈
      in StepRead.step-in i0 i1 (sh 4 f) (sh 4 z) (shN 4 N) (w ∷ c ∷ s ∷ q ∷ γ) tg oc (hout c w rec .snd)
           (λ d w' d∈ rec' → hout d w' rec' .snd)
           (λ d d∈ → hin d (ob .fst {x = c .fst} {y = d .fst} d∈ c∈))
           (λ d od d∈ → sup d od (ob .fst {x = c .fst} {y = d} d∈ c∈)))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module HierRead {m : ℕ} (a p f z : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Av = (lookup a γ) .fst
    Pv = (lookup p γ) .fst
    Zv = (lookup z γ) .fst
```

```agda
  hier-sound : ⟨ γ ⊨ hierAt a p f z N ⟩♯ → IsOrd Pv → Av ≡ Lset Pv
  hier-sound (ha , hs) op = StepRead.step-out a p f z N γ tg hs (ve .fst) (ve .snd)
    where
    ve = ApproxRead.approx-out f p z N γ tg ha op
```

```agda
  hier-complete : (op : IsOrd Pv) → Av ≡ Lset Pv → IsHier Pv (lookup f γ)
                → ((c : V♯) (oc : IsOrd c) → c ∈ᵗ Pv → Supply Zv c oc)
                → ⟨ γ ⊨ hierAt a p f z N ⟩♯
  hier-complete op aq sp sup =
      ApproxRead.approx-in f p z N γ tg op sp sup
```

```agda
    , StepRead.step-in a p f z N γ tg op aq
        (λ c w c∈ rec → hier-out Pv op (lookup f γ) sp c w rec .snd)
        (hier-in Pv op (lookup f γ) sp) sup
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Inner where
```
</summary>
<div class="submodule-fold-content">

```agda
  N14 : Fin 10 → Fin 14
  N14 k = weakenFin (weakenFin (weakenFin (weakenFin k)))
```

```agda
  ff aa pp zz : Fin 14
  ff = sh 10 (i0 {3})
  aa = sh 11 (i0 {2})
  pp = sh 12 (i0 {1})
  zz = sh 13 (i0 {0})
```

```agda
  opaque
    inner : Formula S 14
    inner = pins N14 ∧̇ hierAt aa pp ff zz N14
```

```agda
  opaque
    unfolding inner satAt defAt
```

```agda
    Δ₀-inner : Δ₀ inner
    Δ₀-inner = checkΔ₀ inner tt
```

```agda
  opaque
    unfolding inner
```

```agda
    inner-out : (γ : Vec S 14) → ⟨ γ ⊨ inner ⟩♯ → ⟨ γ ⊨ pins N14 ⟩♯ × ⟨ γ ⊨ hierAt aa pp ff zz N14 ⟩♯
    inner-out γ h = h
```

```agda
    inner-in : (γ : Vec S 14) → ⟨ γ ⊨ pins N14 ⟩♯ → ⟨ γ ⊨ hierAt aa pp ff zz N14 ⟩♯ → ⟨ γ ⊨ inner ⟩♯
    inner-in γ h1 h2 = h1 , h2
```

```agda
  lastFin : {n : ℕ} → Fin (suc n)
  lastFin {0} = zero
  lastFin {suc n} = suc (lastFin {n})
```

```agda
  wrap : {n : ℕ} → Formula S (suc (suc n)) → Formula S (suc n)
  wrap {n} φ = ∃̇∈ (var (lastFin {n})) φ
```

```agda
  δ-wrap : {n : ℕ} {φ : Formula S (suc (suc n))} → Δ₀ φ → Δ₀ (wrap {n} φ)
  δ-wrap d = δ-∃∈ d
```

```agda
  s13 = wrap {12} inner
  s12 = wrap {11} s13
  s11 = wrap {10} s12
  s10 = wrap {9}  s11
  s9  = wrap {8}  s10
```

```agda
  s8  = wrap {7}  s9
  s7  = wrap {6}  s8
  s6  = wrap {5}  s7
  s5  = wrap {4}  s6
  s4  = wrap {3}  s5
```

```agda
  three : Formula S 3
  three = wrap {2} s4
```

```agda
  Δ₀-three : Δ₀ three
  Δ₀-three =
    δ-wrap (δ-wrap (δ-wrap (δ-wrap (δ-wrap (δ-wrap (δ-wrap
      (δ-wrap (δ-wrap (δ-wrap (δ-wrap Δ₀-inner))))))))))
```

```agda
  opaque
    unfolding inner satAt defAt
```

```agda
    count-three : countFo three ≡ 0
    count-three = refl
```

```agda
  erased : Formula (⊥* {ℓ-suc ℓ}) 3
  erased = Cnt.erase three count-three
```

```agda
  Δ₀-erased : Δ₀ erased
  Δ₀-erased = erase-Δ₀ three count-three Δ₀-three
```

```agda
  unwrap : {n : ℕ} (φ : Formula S (suc (suc n))) (γ : Vec S (suc n)) {P : hProp (ℓ-suc ℓ)} → isNull ℓ P
         → ((x : S) → x .fst ∈ᵗ (lookup (lastFin {n}) γ) .fst → ⟨ (x ∷ γ) ⊨ φ ⟩♯ → ⟨ P ⟩)
         → ⟨ γ ⊨ wrap {n} φ ⟩♯ → ⟨ P ⟩
  unwrap φ γ {P} nP k h = rec♯ P nP (λ { (x , xz , hx) → k x xz hx }) h
```

```agda
  wrap-in : {n : ℕ} (φ : Formula S (suc (suc n))) (γ : Vec S (suc n)) (x : S)
          → x .fst ∈ᵗ (lookup (lastFin {n}) γ) .fst → ⟨ (x ∷ γ) ⊨ φ ⟩♯ → ⟨ γ ⊨ wrap {n} φ ⟩♯
  wrap-in φ γ x m h = ∣ x , (m , h) ∣♯
```

</div>
</details>

```agda
stageFo : Formula (⊥* {ℓ-suc ℓ}) 3
stageFo = isOrd-at-p ∧̇ Inner.erased
```

```agda
Δ₀-stageFo : Δ₀ stageFo
Δ₀-stageFo = δ-∧ Δ₀-isOrd-at-p Inner.Δ₀-erased
```

```agda
read : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec S n)
     → (δ ⊨ embed φ) ≡ (map (λ p → p .fst) δ ⊨ₚ φ)
read {n} {φ} dφ δ =
    AbsL.abs₀ (mapΔ₀ ⊥*-rec dφ) δ
  ∙ embed-⊨ 𝒮ᵥ {K = S} (λ p → p .fst) φ (map (λ p → p .fst) δ)
```

```agda
  ∙ cong (λ ι → let module I = SemV.At (⊥* {ℓ-suc ℓ}) ι in map (λ p → p .fst) δ I.⊨ φ)
         (funExt (λ b → ⊥*-rec b))
```

```agda
ord-out : (a p z : S) → ⟨ (a ∷ p ∷ z ∷ []) ⊨ embed isOrd-at-p ⟩♯ → IsOrd (p .fst)
ord-out a p z h =
    ( λ {x} {y} y∈x x∈p → h .fst (down p x x∈p) x∈p (down (down p x x∈p) y y∈x) y∈x )
  , ( λ x x∈p {y} {u} u∈y y∈x →
        h .snd (down p x x∈p) x∈p (down (down p x x∈p) y y∈x) y∈x
```

```agda
          (down (down (down p x x∈p) y y∈x) u u∈y) u∈y )
```

```agda
ord-in : (a p z : S) → IsOrd (p .fst) → ⟨ (a ∷ p ∷ z ∷ []) ⊨ embed isOrd-at-p ⟩♯
ord-in a p z op =
    (λ x x∈p y y∈x → op .fst {x = x .fst} {y = y .fst} y∈x x∈p)
  , (λ x x∈p y y∈x u u∈y → op .snd (x .fst) x∈p {x = y .fst} {y = u .fst} u∈y y∈x)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module Sound where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Inner
```

```agda
  finish : (γ : Vec S 14) → ⟨ γ ⊨ inner ⟩♯ → IsOrd ((lookup pp γ) .fst)
         → (lookup aa γ) .fst ≡ Lset ((lookup pp γ) .fst)
  finish γ h op = HierRead.hier-sound aa pp ff zz N14 γ tg (inner-out γ h .snd) op
    where
    tg : Tags γ N14
```

```agda
    tg = PinsRead.pins-out N14 γ (inner-out γ h .fst)
```

```agda
  sound-L : (a p z : S) → ⟨ (a ∷ p ∷ z ∷ []) ⊨ embed stageFo ⟩♯ → a .fst ≡ Lset (p .fst)
  sound-L a p z (ho , hφ) =
    go (subst (λ ψ → ⟨ (a ∷ p ∷ z ∷ []) ⊨ ψ ⟩♯) (Cnt.erase-inv three count-three) hφ)
    where
    ordp : IsOrd (p .fst)
```

```agda
    ordp = ord-out a p z ho
```

```agda
    G : hProp (ℓ-suc ℓ)
    G = (a .fst ≡ Lset (p .fst)) , trunc (a .fst) (Lset (p .fst))

    nG : isNull ℓ G
    nG P d f = sep P d (a .fst) (Lset (p .fst)) f
```

```agda
    go : ⟨ (a ∷ p ∷ z ∷ []) ⊨ three ⟩♯ → ⟨ G ⟩
    go =
      unwrap s4 (a ∷ p ∷ z ∷ []) {G} nG λ F mF →
      unwrap s5 (F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x9 m9 →
      unwrap s6 (x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x8 m8 →
```

```agda
      unwrap s7 (x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x7 m7 →
      unwrap s8 (x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x6 m6 →
      unwrap s9 (x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x5 m5 →
      unwrap s10 (x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x4 m4 →
      unwrap s11 (x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x3 m3 →
```

```agda
      unwrap s12 (x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x2 m2 →
      unwrap s13 (x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x1 m1 →
      unwrap inner (x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG
        λ x0 m0 hm →
          finish (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) hm ordp
```

</div>
</details>

```agda
stage-sound : (a p z : V♯) → ⟨ isL a ⟩ → ⟨ isL p ⟩ → ⟨ isL z ⟩
            → ⟨ (a ∷ p ∷ z ∷ []) ⊨ₚ stageFo ⟩♯ → a ≡ Lset p
stage-sound a p z la lp lz h =
  Sound.sound-L (a , la) (p , lp) (z , lz)
    (subst ⟨_⟩♯ (sym (read Δ₀-stageFo ((a , la) ∷ (p , lp) ∷ (z , lz) ∷ []))) h)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module Complete (lam : V♯) (ad : Adequate lam) (p : V♯) (op : IsOrd p) (p∈λ : p ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Inner
  open Adequate lam ad using ( ord; succ; ω∈; wit )
```

```agda
  private
    tr : (x y : V♯) → x ∈ᵗ lam → y ∈ᵗ x → y ∈ᵗ lam
    tr x y x∈ y∈ = ord .fst {x = x} {y = y} y∈ x∈
```

```agda
    ∅∈λ : ∅ ∈ᵗ lam
    ∅∈λ = tr ω ∅ ω∈ (#∈ω zero)
```

```agda
    module B = Bound lam ord succ ∅∈λ using ( num∈λ )
```

```agda
    K : V♯
    K = Lset lam
```

```agda
    Lset∈K : (c : V♯) → c ∈ᵗ lam → Lset c ∈ᵗ K
    Lset∈K c c∈ = Lset-mono {α = lam} {β = sucV c} (succ c c∈) (Lset∈suc c)
```

```agda
    num∈K : (k : ℕ) → # k ∈ᵗ K
    num∈K k = subst (λ u → u ∈ᵗ K) (numeralL-fst k) (B.num∈λ k)
```

```agda
  aS pS zS F : S
  aS = LsetS p op
  pS = p , At.cL p op
  zS = LsetS lam ord
  F = At.hier p op
```

```agda
  E : Vec S 14
  E = nn 0 ∷ nn 1 ∷ nn 2 ∷ nn 3 ∷ nn 4 ∷ nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9
    ∷ F ∷ aS ∷ pS ∷ zS ∷ []
```

```agda
  tg : Tags E N14
  tg zero = refl
  tg (suc zero) = refl
  tg (suc (suc zero)) = refl
  tg (suc (suc (suc zero))) = refl
```

```agda
  tg (suc (suc (suc (suc zero)))) = refl
  tg (suc (suc (suc (suc (suc zero))))) = refl
  tg (suc (suc (suc (suc (suc (suc zero)))))) = refl
  tg (suc (suc (suc (suc (suc (suc (suc zero))))))) = refl
  tg (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = refl
```

```agda
  tg (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = refl
```

```agda
  sup : (c : V♯) (oc : IsOrd c) → c ∈ᵗ p → Supply K c oc
  sup c oc c∈ = w .snd .snd .fst , ( w .snd .fst , ( w .snd .snd .snd , Lset∈K (sucV c) (succ c c∈λ) ))
    where
    c∈λ : c ∈ᵗ lam
    c∈λ = tr p c p∈λ c∈
```

```agda
    w = wit c c∈λ oc
```

```agda
  hm : ⟨ E ⊨ inner ⟩♯
  hm = inner-in E (PinsRead.pins-in N14 E tg)
         (HierRead.hier-complete aa pp ff zz N14 E tg op refl (hierL-spec p (At.cL p op) op) sup)
```

```agda
  FK : F .fst ∈ᵗ K
  FK = wit p p∈λ op .fst
```

```agda
  h3 : ⟨ (aS ∷ pS ∷ zS ∷ []) ⊨ three ⟩♯
  h3 =
    wrap-in s4 (aS ∷ pS ∷ zS ∷ []) F FK (
    wrap-in s5 (F ∷ aS ∷ pS ∷ zS ∷ []) (nn 9) (num∈K 9) (
    wrap-in s6 (nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 8) (num∈K 8) (
```

```agda
    wrap-in s7 (nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 7) (num∈K 7) (
    wrap-in s8 (nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 6) (num∈K 6) (
    wrap-in s9 (nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 5) (num∈K 5) (
    wrap-in s10 (nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 4) (num∈K 4) (
    wrap-in s11 (nn 4 ∷ nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 3) (num∈K 3) (
```

```agda
    wrap-in s12 (nn 3 ∷ nn 4 ∷ nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 2) (num∈K 2) (
    wrap-in s13 (nn 2 ∷ nn 3 ∷ nn 4 ∷ nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 1) (num∈K 1) (
    wrap-in inner (nn 1 ∷ nn 2 ∷ nn 3 ∷ nn 4 ∷ nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 0) (num∈K 0)
      hm))))))))))
```

```agda
  hφ : ⟨ (aS ∷ pS ∷ zS ∷ []) ⊨ embed erased ⟩♯
  hφ = subst (λ ψ → ⟨ (aS ∷ pS ∷ zS ∷ []) ⊨ ψ ⟩♯) (sym (Cnt.erase-inv three count-three)) h3
```

```agda
  complete : ⟨ (Lset p ∷ p ∷ Lset lam ∷ []) ⊨ₚ stageFo ⟩♯
  complete = subst ⟨_⟩♯ (read Δ₀-stageFo (aS ∷ pS ∷ zS ∷ [])) (ord-in aS pS zS op , hφ)
```

</div>
</details>

```agda
stage-complete : (γ : V♯) → Adequate γ → (p : V♯) → IsOrd p → p ∈ᵗ γ
               → ⟨ (Lset p ∷ p ∷ Lset γ ∷ []) ⊨ₚ stageFo ⟩♯
stage-complete γ ad p op p∈ = Complete.complete γ ad p op p∈
```
