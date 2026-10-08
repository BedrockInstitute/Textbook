```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Finite environments as set-coded graphs
<!--zh-->
# 作为集合编码图的有穷环境
<!--ja-->
# 集合で符号化した有限環境
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter represents a finite environment as a set, the graph of pairs of a numeral index with its value, and proves with `lookup-spec`{.Agda} that lookup in this graph is exact. It then writes bounded formulas `sucAt`{.Agda}, `shiftPairAt`{.Agda} and `consAt`{.Agda} saying that one index is the successor of another, that one entry is the shift of another, and that one graph is an environment extended by a new value, each with an adequacy theorem. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把有穷环境表示为一个集合，即「数码下标与取值」之对的图，并用 `lookup-spec`{.Agda} 证明在这张图中的查值是精确的。随后写出有界公式 `sucAt`{.Agda}、`shiftPairAt`{.Agda} 和 `consAt`{.Agda}，分别说出一个下标是另一个的后继、一个条目是另一个移位的结果、一张图是环境添加一个新值后的扩张，每条都附有充分性定理。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は有限環境を集合として、すなわち「数項の添字とその値」の対のグラフとして表し、`lookup-spec`{.Agda} によってこのグラフでの参照が正確であることを示す。続いて有界な論理式 `sucAt`{.Agda}、`shiftPairAt`{.Agda}、`consAt`{.Agda} を書き下す。これらはそれぞれ、ある添字が別の添字の後者であること、ある項目が別の項目の移動であること、あるグラフが環境に新しい値を加えた拡張であることを述べ、各々に妥当性定理を伴う。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.Environment {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; map♯; bind♯; null∥∥♯; recΩ )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.Syntax using ( var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; ∀̇∈; ∃̇∈; ⊥̇ )
open import FOL.LevyHierarchy using ( checkΔ₀; Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-∀∈ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; sett; _∈_; 𝒮ᵥ; extensionality; Path♯; nullPath )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr)
  using ( ⁅_,_⁆; ⁅_⁆s; ∅; ∅-empty; sucV; ∈sucV→; ∈sucV-inl; self∈sucV; #_ )
open import V.Coding {ℓ} (Ω♯r→Ω₀r Ωr) using ( pr; pr-inj; #-inj′ )
open import L.Coding.PairFormulas {ℓ} Ωr
  using ( prAt; prAt-adequate; prChar-fwd; prChar-bwd
        ; ∈pair-introL; ∈pair-introR )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Sum using () renaming ( map to sumMap )
open import Cubical.Data.FinData using ( inj-toℕ )
```

```agda
module Sem = FOL.Semantics 𝒮ᵥ (sheafTruth V♯)
open Sem.At V♯ id using ( _⊨_; ⟦_⟧ )
```

```agda
env : ∀ {n} → (Fin n → V♯) → V♯
env {n} g = sett (Lift {ℓ-zero} {ℓ} (Fin n))
                 (λ li → pr (# (toℕ (lower li))) (g (lower li)))
```

```agda
lookup-spec : ∀ {n} (g : Fin n → V♯) (i : Fin n) (v : V♯)
  → (pr (# (toℕ i)) v ∈ env g) ≡ (Path♯ v (g i) , nullPath v (g i))
lookup-spec {n} g i v = hProp♯≡ fwd bwd
  where
  step : (lj : Lift {ℓ-zero} {ℓ} (Fin n))
       → pr (# (toℕ (lower lj))) (g (lower lj)) ≡ pr (# (toℕ i)) v
       → v ≡ g i
  step lj e = sym (ps .snd) ∙ cong g (inj-toℕ (#-inj′ (ps .fst)))
    where
    ps : (# (toℕ (lower lj)) ≡ # (toℕ i)) × (g (lower lj) ≡ v)
    ps = pr-inj e
  fwd : pr (# (toℕ i)) v ∈ᵗ env g → v ≡ g i
  fwd = recΩ (Path♯ v (g i) , nullPath v (g i)) (λ t → step (t .fst) (t .snd))
  bwd : v ≡ g i → pr (# (toℕ i)) v ∈ᵗ env g
  bwd e = ∣ lift i , cong (pr (# (toℕ i))) (sym e) ∣♯
```

```agda
sucAt : ∀ {n} → Fin n → Fin n → Formula V♯ n
sucAt i j = (var i ∈̇ var j)
         ∧̇ ((∀̇∈ (var i) (var zero ∈̇ var (suc j)))
         ∧̇ (∀̇∈ (var j) ((var zero ∈̇ var (suc i)) ∨̇ (var zero ≐ var (suc i)))))

Δ₀-sucAt : ∀ {n} (i j : Fin n) → Δ₀ (sucAt i j)
Δ₀-sucAt i j = δ-∧ δ-∈ (δ-∧ (δ-∀∈ δ-∈) (δ-∀∈ (δ-∨ δ-∈ δ-≐)))

private
  suc-char : (I J : V♯)
    → I ∈ᵗ J
    → ((z : V♯) → z ∈ᵗ I → z ∈ᵗ J)
    → ((z : V♯) → z ∈ᵗ J → ∥ (z ∈ᵗ I) ⊎ (z ≡ I) ∥♯[ ℓ ])
    → J ≡ sucV I
  suc-char I J hIJ mono cover = extensionality J (sucV I) sub₁ sub₂
    where
    sub₁ : (z : V♯) → z ∈ᵗ J → z ∈ᵗ sucV I
    sub₁ z z∈J = recΩ (z ∈ sucV I)
      (⊎-rec
        (λ h → ∈sucV-inl h)
        (λ e → subst (_∈ᵗ sucV I) (sym e) (self∈sucV I)))
      (cover z z∈J)
    sub₂ : (z : V♯) → z ∈ᵗ sucV I → z ∈ᵗ J
    sub₂ z z∈s = recΩ (z ∈ J)
      (⊎-rec
        (λ h → mono z h)
        (λ e → subst (_∈ᵗ J) (sym e) hIJ))
      (∈sucV→ z∈s)

  suc-intro : (I J : V♯) → J ≡ sucV I
    → (I ∈ᵗ J)
    × (((z : V♯) → z ∈ᵗ I → z ∈ᵗ J)
    × ((z : V♯) → z ∈ᵗ J → ∥ (z ∈ᵗ I) ⊎ (z ≡ I) ∥♯[ ℓ ]))
  suc-intro I J e =
      subst (I ∈ᵗ_) (sym e) (self∈sucV I)
    , (λ z h → subst (z ∈ᵗ_) (sym e) (∈sucV-inl h))
    , (λ z z∈J → ∈sucV→ (subst (z ∈ᵗ_) e z∈J))

sucAt-adequate : ∀ {n} (i j : Fin n) (γ : Vec V♯ n)
  → (γ ⊨ sucAt i j)
  ≡ (Path♯ (⟦ var j ⟧ γ) (sucV (⟦ var i ⟧ γ))
    , nullPath (⟦ var j ⟧ γ) (sucV (⟦ var i ⟧ γ)))
sucAt-adequate i j γ = hProp♯≡
  (λ h → suc-char (⟦ var i ⟧ γ) (⟦ var j ⟧ γ) (h .fst) (h .snd .fst) (h .snd .snd))
  (suc-intro (⟦ var i ⟧ γ) (⟦ var j ⟧ γ))
```

```agda
shiftPairAt : ∀ {n} → Fin n → Fin n → Formula V♯ n
shiftPairAt p' p =
  ∃̇∈ (var p)
    (∃̇∈ (var zero)
      (∃̇∈ (var (suc zero))
        (∃̇∈ (var (suc (suc (suc p'))))
          (∃̇∈ (var zero)
            ( prAt (suc (suc (suc (suc (suc p)))))
                   (suc (suc (suc zero))) (suc (suc zero))
            ∧̇ ( prAt (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero))
            ∧̇ sucAt (suc (suc (suc zero))) zero ))))))

shiftPairAt-adequate : ∀ {n} (p' p : Fin n) (γ : Vec V♯ n)
  → (γ ⊨ shiftPairAt p' p)
  ≡ (∥ Σ[ i ∶ V♯ ] Σ[ v ∶ V♯ ]
       ((⟦ var p ⟧ γ ≡ pr i v) × (⟦ var p' ⟧ γ ≡ pr (sucV i) v)) ∥♯ₚ[ ℓ ]
    , null∥∥♯ _)
shiftPairAt-adequate p' p γ = hProp♯≡ fwd bwd
  where
  P : V♯
  P = ⟦ var p ⟧ γ
  P' : V♯
  P' = ⟦ var p' ⟧ γ
  Tgt : Type (ℓ-suc ℓ)
  Tgt = ∥ Σ[ i ∶ V♯ ] Σ[ v ∶ V♯ ] ((P ≡ pr i v) × (P' ≡ pr (sucV i) v)) ∥♯[ ℓ ]

  conclude : (c i v c' j : V♯)
    → ⟨ (j ∷ c' ∷ v ∷ i ∷ c ∷ γ)
        ⊨ prAt (suc (suc (suc (suc (suc p))))) (suc (suc (suc zero))) (suc (suc zero)) ⟩♯
    → ⟨ (j ∷ c' ∷ v ∷ i ∷ c ∷ γ)
        ⊨ prAt (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero)) ⟩♯
    → ⟨ (j ∷ c' ∷ v ∷ i ∷ c ∷ γ) ⊨ sucAt (suc (suc (suc zero))) zero ⟩♯
    → Tgt
  conclude c i v c' j sat₁ sat₂ sat₃ =
    ∣ i , v
    , subst ⟨_⟩♯
        (prAt-adequate (suc (suc (suc (suc (suc p)))))
          (suc (suc (suc zero))) (suc (suc zero)) (j ∷ c' ∷ v ∷ i ∷ c ∷ γ))
        sat₁
    , (subst ⟨_⟩♯
        (prAt-adequate (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero))
          (j ∷ c' ∷ v ∷ i ∷ c ∷ γ))
        sat₂
       ∙ cong (λ z → pr z v)
          (subst ⟨_⟩♯
            (sucAt-adequate (suc (suc (suc zero))) zero (j ∷ c' ∷ v ∷ i ∷ c ∷ γ))
            sat₃))
    ∣♯

  fwd : ⟨ γ ⊨ shiftPairAt p' p ⟩♯ → Tgt
  fwd h = bind♯ h (λ t₁ →
    bind♯ (t₁ .snd .snd) (λ t₂ →
    bind♯ (t₂ .snd .snd) (λ t₃ →
    bind♯ (t₃ .snd .snd) (λ t₄ →
    bind♯ (t₄ .snd .snd) (λ t₅ →
      conclude (t₁ .fst) (t₂ .fst) (t₃ .fst) (t₄ .fst) (t₅ .fst)
        (t₅ .snd .snd .fst) (t₅ .snd .snd .snd .fst) (t₅ .snd .snd .snd .snd))))))

  build : (i v : V♯) → P ≡ pr i v → P' ≡ pr (sucV i) v → ⟨ γ ⊨ shiftPairAt p' p ⟩♯
  build i v eP eP' =
    ∣ ⁅ i , v ⁆
    , subst (⁅ i , v ⁆ ∈ᵗ_) (sym eP)
        (∈pair-introR {u = ⁅ i ⁆s} {v = ⁅ i , v ⁆} {y = ⁅ i , v ⁆} refl)
    , ∣ i , ∈pair-introL {u = i} {v = v} {y = i} refl
      , ∣ v , ∈pair-introR {u = i} {v = v} {y = v} refl
        , ∣ ⁅ sucV i , v ⁆
          , subst (⁅ sucV i , v ⁆ ∈ᵗ_) (sym eP')
              (∈pair-introR {u = ⁅ sucV i ⁆s} {v = ⁅ sucV i , v ⁆}
                            {y = ⁅ sucV i , v ⁆} refl)
          , ∣ sucV i
            , ∈pair-introL {u = sucV i} {v = v} {y = sucV i} refl
            , subst ⟨_⟩♯
                (sym (prAt-adequate (suc (suc (suc (suc (suc p)))))
                  (suc (suc (suc zero))) (suc (suc zero))
                  (sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ)))
                eP
            , subst ⟨_⟩♯
                (sym (prAt-adequate (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero))
                  (sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ)))
                eP'
            , subst ⟨_⟩♯
                (sym (sucAt-adequate (suc (suc (suc zero))) zero
                  (sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ)))
                refl
            ∣♯
          ∣♯
        ∣♯
      ∣♯
    ∣♯

  bwd : Tgt → ⟨ γ ⊨ shiftPairAt p' p ⟩♯
  bwd = recΩ (γ ⊨ shiftPairAt p' p)
    (λ t → build (t .fst) (t .snd .fst) (t .snd .snd .fst) (t .snd .snd .snd))
```

```agda
sgl0At : ∀ {n} → Fin n → Formula V♯ n
sgl0At k = (∃̇∈ (var k) (∀̇∈ (var zero) ⊥̇))
        ∧̇ (∀̇∈ (var k) (∀̇∈ (var zero) ⊥̇))

pair0At : ∀ {n} → Fin n → Fin n → Formula V♯ n
pair0At k j = (∃̇∈ (var k) (∀̇∈ (var zero) ⊥̇))
           ∧̇ ((var j ∈̇ var k)
           ∧̇ (∀̇∈ (var k) ((∀̇∈ (var zero) ⊥̇) ∨̇ (var zero ≐ var (suc j)))))

tag0At : ∀ {n} → Fin n → Fin n → Formula V♯ n
tag0At s x = (∃̇∈ (var s) (sgl0At zero))
          ∧̇ ((∃̇∈ (var s) (pair0At zero (suc x)))
          ∧̇ (∀̇∈ (var s) (sgl0At zero ∨̇ pair0At zero (suc x))))

private
  Empty' : V♯ → Type (ℓ-suc ℓ)
  Empty' z = (y : V♯) → y ∈ᵗ z → ⊥* {ℓ-suc ℓ}

  empty'→∅ : (z : V♯) → Empty' z → z ≡ ∅
  empty'→∅ z hz = extensionality z ∅
    (λ y h → ⊥*-rec (hz y h))
    (λ y h → ⊥₀-rec (∅-empty y h))

  ∅→empty' : (z : V♯) → z ≡ ∅ → Empty' z
  ∅→empty' z e y y∈z = lift (∅-empty y (subst (y ∈ᵗ_) e y∈z))

  EmptySgl : V♯ → Type (ℓ-suc ℓ)
  EmptySgl w = ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ w) × Empty' z) ∥♯[ ℓ ]
            × ((z : V♯) → z ∈ᵗ w → Empty' z)

  EmptyPair : V♯ → V♯ → Type (ℓ-suc ℓ)
  EmptyPair W w = ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ w) × Empty' z) ∥♯[ ℓ ]
               × ((W ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → ∥ Empty' z ⊎ (z ≡ W) ∥♯[ ℓ ]))

  SglOf∅ : V♯ → Type (ℓ-suc ℓ)
  SglOf∅ w = (∅ ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → z ≡ ∅)

  PairOf∅ : V♯ → V♯ → Type (ℓ-suc ℓ)
  PairOf∅ W w = (∅ ∈ᵗ w) × ((W ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → ∥ (z ≡ ∅) ⊎ (z ≡ W) ∥♯[ ℓ ]))

  empty-member : (w : V♯) → ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ w) × Empty' z) ∥♯[ ℓ ] → ∅ ∈ᵗ w
  empty-member w = recΩ (∅ ∈ w)
    (λ t → subst (_∈ᵗ w) (empty'→∅ (t .fst) (t .snd .snd)) (t .snd .fst))

  EmptySgl→SglOf∅ : (w : V♯) → EmptySgl w → SglOf∅ w
  EmptySgl→SglOf∅ w (h₁ , hall) = empty-member w h₁ , (λ z hz → empty'→∅ z (hall z hz))

  EmptyPair→PairOf∅ : (W w : V♯) → EmptyPair W w → PairOf∅ W w
  EmptyPair→PairOf∅ W w (h₁ , hW , hall) = empty-member w h₁ , hW
    , (λ z hz → map♯ (sumMap (empty'→∅ z) (λ e → e)) (hall z hz))

  SglOf∅→EmptySgl : (w : V♯) → SglOf∅ w → EmptySgl w
  SglOf∅→EmptySgl w (h∅ , hall) =
      (∣ ∅ , (h∅ , ∅→empty' ∅ refl) ∣♯)
    , (λ z z∈w → ∅→empty' z (hall z z∈w))

  PairOf∅→EmptyPair : (W w : V♯) → PairOf∅ W w → EmptyPair W w
  PairOf∅→EmptyPair W w (h∅ , hW , hall) =
      (∣ ∅ , (h∅ , ∅→empty' ∅ refl) ∣♯)
    , (hW , λ z z∈w → map♯ (⊎-rec (λ e → inl (∅→empty' z e)) (λ e → inr e))
        (hall z z∈w))

  PairWitness : (V♯ → Type (ℓ-suc ℓ)) → (V♯ → Type (ℓ-suc ℓ)) → V♯ → Type (ℓ-suc ℓ)
  PairWitness P R Q = ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × P w) ∥♯[ ℓ ]
    × (∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × R w) ∥♯[ ℓ ]
    × ((y : V♯) → y ∈ᵗ Q → ∥ P y ⊎ R y ∥♯[ ℓ ]))

  map-witness : {P R P' R' : V♯ → Type (ℓ-suc ℓ)} (Q : V♯)
    → ((w : V♯) → P w → P' w) → ((w : V♯) → R w → R' w)
    → PairWitness P R Q → PairWitness P' R' Q
  map-witness Q f g (h₁ , h₂ , h₃) =
      map♯ (λ t → t .fst , (t .snd .fst , f (t .fst) (t .snd .snd))) h₁
    , map♯ (λ t → t .fst , (t .snd .fst , g (t .fst) (t .snd .snd))) h₂
    , (λ y hy → map♯ (sumMap (f y) (g y)) (h₃ y hy))

prChar∅-fwd : (Q W : V♯)
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptySgl w) ∥♯[ ℓ ]
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptyPair W w) ∥♯[ ℓ ]
  → ((y : V♯) → y ∈ᵗ Q → ∥ EmptySgl y ⊎ EmptyPair W y ∥♯[ ℓ ])
  → Q ≡ pr ∅ W
prChar∅-fwd Q W h₁ h₂ h₃ = prChar-fwd Q ∅ W (h .fst) ((h .snd) .fst) ((h .snd) .snd)
  where
  h : PairWitness SglOf∅ (PairOf∅ W) Q
  h = map-witness Q EmptySgl→SglOf∅ (EmptyPair→PairOf∅ W) (h₁ , h₂ , h₃)

prChar∅-bwd : (Q W : V♯) → Q ≡ pr ∅ W
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptySgl w) ∥♯[ ℓ ]
  × (∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptyPair W w) ∥♯[ ℓ ]
  × ((y : V♯) → y ∈ᵗ Q → ∥ EmptySgl y ⊎ EmptyPair W y ∥♯[ ℓ ]))
prChar∅-bwd Q W e = map-witness Q SglOf∅→EmptySgl (PairOf∅→EmptyPair W) (prChar-bwd Q ∅ W e)

tag0At-adequate : ∀ {n} (s x : Fin n) (γ : Vec V♯ n)
                → (γ ⊨ tag0At s x)
                ≡ (Path♯ (⟦ var s ⟧ γ) (pr ∅ (⟦ var x ⟧ γ))
                  , nullPath (⟦ var s ⟧ γ) (pr ∅ (⟦ var x ⟧ γ)))
tag0At-adequate s x γ = hProp♯≡
  (λ h → prChar∅-fwd _ _ (h .fst) (h .snd .fst) (h .snd .snd))
  (λ e → prChar∅-bwd _ _ e)
```

```agda
cons : ∀ {ℓ'} {X : Type ℓ'} {n : ℕ} → X → (Fin n → X) → Fin (suc n) → X
cons m g zero    = m
cons m g (suc i) = g i

consAt : ∀ {n} → Fin n → Fin n → Fin n → Formula V♯ n
consAt e' m e =
  (∃̇∈ (var e') (tag0At zero (suc m)))
  ∧̇ ((∀̇∈ (var e) (∃̇∈ (var (suc e')) (shiftPairAt zero (suc zero))))
  ∧̇ (∀̇∈ (var e') ((tag0At zero (suc m))
                   ∨̇ (∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero)))))

Δ₀-consAt : ∀ {n} (e' m e : Fin n) → Δ₀ (consAt e' m e)
Δ₀-consAt e' m e = checkΔ₀ (consAt e' m e) tt

consAt-adequate : ∀ {n} (e' m e : Fin n) (γ : Vec V♯ n)
  {k : ℕ} (g : Fin k → V♯)
  → ⟦ var e ⟧ γ ≡ env g
  → (γ ⊨ consAt e' m e)
  ≡ (Path♯ (⟦ var e' ⟧ γ) (env (cons (⟦ var m ⟧ γ) g))
    , nullPath (⟦ var e' ⟧ γ) (env (cons (⟦ var m ⟧ γ) g)))
consAt-adequate e' m e γ {k} g hE = hProp♯≡ fwd bwd
  where
  M : V♯
  M = ⟦ var m ⟧ γ
  E : V♯
  E = ⟦ var e ⟧ γ
  E' : V♯
  E' = ⟦ var e' ⟧ γ
  G' : Fin (suc k) → V♯
  G' = cons M g

  shift-path : {a b x y : V♯} → pr a x ≡ pr b y → pr (sucV a) x ≡ pr (sucV b) y
  shift-path {a} {b} {x} {y} e = cong₂ (λ a b → pr (sucV a) b) (p .fst) (p .snd)
    where
    p : (a ≡ b) × (x ≡ y)
    p = pr-inj e

  classify : ((y : V♯) → y ∈ᵗ E'
               → ∥ ⟨ (y ∷ γ) ⊨ tag0At zero (suc m) ⟩♯
                 ⊎ ⟨ (y ∷ γ) ⊨ ∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero) ⟩♯ ∥♯[ ℓ ])
           → (y : V♯) → y ∈ᵗ E' → y ∈ᵗ env G'
  classify h₃ y y∈E' = recΩ (y ∈ env G')
    (⊎-rec
      (λ tsat →
        ∣ lift zero
        , sym (subst ⟨_⟩♯ (tag0At-adequate zero (suc m) (y ∷ γ)) tsat) ∣♯)
      (λ ssat → recΩ (y ∈ env G')
        (λ t₁ → recΩ (y ∈ env G')
          (λ t₂ → recΩ (y ∈ env G')
            (λ t₃ →
                ∣ lift (suc (lower (t₂ .fst)))
                , sym (shift-path (sym (t₃ .snd .snd .fst) ∙ sym (t₂ .snd)))
                ∙ sym (t₃ .snd .snd .snd) ∣♯)
            (subst ⟨_⟩♯ (shiftPairAt-adequate (suc zero) zero (t₁ .fst ∷ y ∷ γ))
                   (t₁ .snd .snd)))
          (subst (t₁ .fst ∈ᵗ_) hE (t₁ .snd .fst)))
        ssat))
    (h₃ y y∈E')

  covered : ⟨ γ ⊨ ∃̇∈ (var e') (tag0At zero (suc m)) ⟩♯
          → ((p : V♯) → p ∈ᵗ E
              → ⟨ (p ∷ γ) ⊨ ∃̇∈ (var (suc e')) (shiftPairAt zero (suc zero)) ⟩♯)
          → (y : V♯) → y ∈ᵗ env G' → y ∈ᵗ E'
  covered h₁ h₂ y y∈G' = recΩ (y ∈ E')
    (λ t → byKey (lower (t .fst)) (t .snd))
    y∈G'
    where
    byKey : (j : Fin (suc k)) → pr (# (toℕ j)) (G' j) ≡ y → y ∈ᵗ E'
    byKey zero eq = recΩ (y ∈ E')
      (λ t →
        subst (_∈ᵗ E')
          (subst ⟨_⟩♯ (tag0At-adequate zero (suc m) (t .fst ∷ γ)) (t .snd .snd) ∙ eq)
          (t .snd .fst))
      h₁
    byKey (suc i₀) eq = recΩ (y ∈ E')
      (λ t₁ → recΩ (y ∈ E')
        (λ t₂ →
          subst (_∈ᵗ E')
            (t₂ .snd .snd .snd
             ∙ shift-path (sym (t₂ .snd .snd .fst))
             ∙ eq)
            (t₁ .snd .fst))
        (subst ⟨_⟩♯
          (shiftPairAt-adequate zero (suc zero) (t₁ .fst ∷ pr (# (toℕ i₀)) (g i₀) ∷ γ))
          (t₁ .snd .snd)))
      (h₂ (pr (# (toℕ i₀)) (g i₀))
          (subst (pr (# (toℕ i₀)) (g i₀) ∈ᵗ_) (sym hE) ∣ lift i₀ , refl ∣♯))

  fwd : ⟨ γ ⊨ consAt e' m e ⟩♯ → E' ≡ env G'
  fwd h = extensionality E' (env G') (classify (h .snd .snd)) (covered (h .fst) (h .snd .fst))

  bwd : E' ≡ env G' → ⟨ γ ⊨ consAt e' m e ⟩♯
  bwd e'eq =
      ∣ pr (# 0) M
      , subst (pr (# 0) M ∈ᵗ_) (sym e'eq) ∣ lift zero , refl ∣♯
      , subst ⟨_⟩♯ (sym (tag0At-adequate zero (suc m) (pr (# 0) M ∷ γ))) refl ∣♯
    , (λ p p∈E → recΩ ((p ∷ γ) ⊨ ∃̇∈ (var (suc e')) (shiftPairAt zero (suc zero)))
        (λ t →
          ∣ pr (# (suc (toℕ (lower (t .fst))))) (g (lower (t .fst)))
          , subst (pr (# (suc (toℕ (lower (t .fst))))) (g (lower (t .fst))) ∈ᵗ_)
              (sym e'eq) ∣ lift (suc (lower (t .fst))) , refl ∣♯
          , subst ⟨_⟩♯
              (sym (shiftPairAt-adequate zero (suc zero)
                (pr (# (suc (toℕ (lower (t .fst))))) (g (lower (t .fst))) ∷ p ∷ γ)))
              ∣ # (toℕ (lower (t .fst))) , g (lower (t .fst)) , sym (t .snd) , refl ∣♯ ∣♯)
        (subst (p ∈ᵗ_) hE p∈E))
    , (λ p' p'∈E' → recΩ ((p' ∷ γ) ⊨ (tag0At zero (suc m)
                          ∨̇ (∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero))))
        (λ t → byKey' p' (lower (t .fst)) (t .snd))
        (subst (p' ∈ᵗ_) e'eq p'∈E'))
    where
    byKey' : (p' : V♯) (j : Fin (suc k))
           → pr (# (toℕ j)) (G' j) ≡ p'
           → ∥ ⟨ (p' ∷ γ) ⊨ tag0At zero (suc m) ⟩♯
             ⊎ ⟨ (p' ∷ γ) ⊨ ∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero) ⟩♯ ∥♯[ ℓ ]
    byKey' p' zero eq =
      ∣ inl (subst ⟨_⟩♯ (sym (tag0At-adequate zero (suc m) (p' ∷ γ))) (sym eq)) ∣♯
    byKey' p' (suc i₀) eq =
      ∣ inr ∣ pr (# (toℕ i₀)) (g i₀)
            , subst (pr (# (toℕ i₀)) (g i₀) ∈ᵗ_) (sym hE)
                ∣ lift i₀ , refl ∣♯
            , subst ⟨_⟩♯
                (sym (shiftPairAt-adequate (suc zero) zero
                  (pr (# (toℕ i₀)) (g i₀) ∷ p' ∷ γ)))
                ∣ # (toℕ i₀) , g i₀ , refl , sym eq ∣♯ ∣♯ ∣♯
```
