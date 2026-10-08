```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The satisfaction graph
<!--zh-->
# 满足关系的图
<!--ja-->
# 充足関係のグラフ
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter writes the binary formula `satGraph`{.Agda}, which relates a key and a set exactly when some candidate table, with a closed domain and the canonical tags and environment tower, satisfies the table specification and records the set at the key. It proves with `graph-in`{.Agda} and `graph-out`{.Agda} that satisfying the formula is equivalent to the sheaf existence of such local data, without yet choosing a table. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章写出二元公式 `satGraph`{.Agda}，它在恰好存在这样一张候选表时把一个键与一个集合联系起来：该表的定义域封闭，采用规范的标签与环境塔，满足表规格，并在该键处记录该集合。本章用 `graph-in`{.Agda} 与 `graph-out`{.Agda} 证明，满足该公式等价于这种局部数据的层化存在，但此时还不选定任何一张表。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は二項の論理式 `satGraph`{.Agda} を書き下す。これは、ある候補の表が存在して、その定義域が閉じ、標準的なタグと環境の塔を用い、表の仕様を満たし、その鍵にその集合を記録するときちょうど、鍵と集合を結びつける。`graph-in`{.Agda} と `graph-out`{.Agda} により、この論理式を満たすことがそのような局所データの層化存在と同値であることを証明するが、この段階ではまだ表を選ばない。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.SatisfactionGraph {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯ )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _≐_; _∧̇_; ∃̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Coding {ℓ} (Ω♯r→Ω₀r Ωr) using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.Model {ℓ} Ωr using ( domAt; appAt; appAt-adequate )
open import L.Coding.Closure {ℓ} Ωr using ( closedAt )
open import L.Coding.Expressions {ℓ} Ωr using ( i0; i1; i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; sh )
open import L.Coding.Quantification {ℓ} Ωr using
  ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; i12; i13 )
open import L.Coding.EnvironmentTower {ℓ} Ωr using ( nn; towerAt )
open import L.Coding.CodeDomain {ℓ} Ωr using ( Tags )
open import L.Coding.SatisfactionClauses {ℓ} Ωr using ( tableAt )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
Bi Ti Ci Ei : ∀ {n} → Fin (14 + n)
Bi = i0
Ti = i1
Ci = i2
Ei = i3
NN : ∀ {n} → Fin 10 → Fin (14 + n)
NN zero = i4
NN (suc zero) = i5
NN (suc (suc zero)) = i6
NN (suc (suc (suc zero))) = i7
NN (suc (suc (suc (suc zero)))) = i8
NN (suc (suc (suc (suc (suc zero))))) = i9
NN (suc (suc (suc (suc (suc (suc zero)))))) = i10
NN (suc (suc (suc (suc (suc (suc (suc zero))))))) = i11
NN (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = i12
NN (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = i13
sh14 : ∀ {n} → Fin n → Fin (14 + n)
sh14 i = sh 14 i
ev : ∀ {n} → (Fin 10 → S) → S → S → S → S → Vec S n → Vec S (14 + n)
ev ν E C T b γ =
  b ∷ T ∷ C ∷ E ∷ ν f0 ∷ ν f1 ∷ ν f2 ∷ ν f3 ∷ ν f4 ∷ ν f5
    ∷ ν f6 ∷ ν f7 ∷ ν f8 ∷ ν f9 ∷ γ
numν : Fin 10 → S
numν k = nn (toℕ k)
numTags : ∀ {n} (E C T b : S) (γ : Vec S n) → Tags (ev numν E C T b γ) NN
numTags E C T b γ zero = refl
numTags E C T b γ (suc zero) = refl
numTags E C T b γ (suc (suc zero)) = refl
numTags E C T b γ (suc (suc (suc zero))) = refl
numTags E C T b γ (suc (suc (suc (suc zero)))) = refl
numTags E C T b γ (suc (suc (suc (suc (suc zero))))) = refl
numTags E C T b γ (suc (suc (suc (suc (suc (suc zero)))))) = refl
numTags E C T b γ (suc (suc (suc (suc (suc (suc (suc zero))))))) = refl
numTags E C T b γ (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = refl
numTags E C T b γ (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = refl
numsAt : ∀ {n} → Formula S (14 + n)
numsAt =
  (var i4 ≐ con (nn 0)) ∧̇ ((var i5 ≐ con (nn 1)) ∧̇ ((var i6 ≐ con (nn 2)) ∧̇
  ((var i7 ≐ con (nn 3)) ∧̇ ((var i8 ≐ con (nn 4)) ∧̇ ((var i9 ≐ con (nn 5)) ∧̇
  ((var i10 ≐ con (nn 6)) ∧̇ ((var i11 ≐ con (nn 7)) ∧̇
  ((var i12 ≐ con (nn 8)) ∧̇ (var i13 ≐ con (nn 9))))))))))
nums-out : ∀ {n} (ν : Fin 10 → S) (E C T b : S) (γ : Vec S n)
         → ⟨ ev ν E C T b γ ⊨ numsAt ⟩♯ → Tags (ev ν E C T b γ) NN
nums-out ν E C T b γ h zero = h .fst
nums-out ν E C T b γ h (suc zero) = h .snd .fst
nums-out ν E C T b γ h (suc (suc zero)) = h .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc zero))) = h .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc zero)))) = h .snd .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc (suc zero))))) = h .snd .snd .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc (suc (suc zero)))))) = h .snd .snd .snd .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc (suc (suc (suc zero))))))) = h .snd .snd .snd .snd .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = h .snd .snd .snd .snd .snd .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = h .snd .snd .snd .snd .snd .snd .snd .snd .snd
nums-in : ∀ {n} (ν : Fin 10 → S) (E C T b : S) (γ : Vec S n)
        → Tags (ev ν E C T b γ) NN → ⟨ ev ν E C T b γ ⊨ numsAt ⟩♯
nums-in ν E C T b γ tg =
    tg f0 , (tg f1 , (tg f2 , (tg f3 , (tg f4 , (tg f5
  , (tg f6 , (tg f7 , (tg f8 , tg f9))))))))
private
  satGraphOn : ∀ {n} → Formula S (14 + n)
             → Fin n → Fin n → Formula S n
  satGraphOn pin x y =
    ∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (( pin
      ∧̇ ( numsAt
      ∧̇ ( towerAt Ei Bi (NN f0)
      ∧̇ ( closedAt Ci
      ∧̇ ( domAt Ti Ci
      ∧̇ ( appAt Ti (sh14 x) (sh14 y)
      ∧̇ tableAt Ti Bi Ci Ei NN ))))))))))))))))))))
private
  GraphWitOn : ∀ {n} → S → Fin n → Fin n → Vec S n → Type (ℓ-suc ℓ)
  GraphWitOn W x y γ =
    Σ[ ν ∶ (Fin 10 → S) ] (Σ[ E ∶ S ] (Σ[ C ∶ S ] (Σ[ T ∶ S ] (Σ[ b ∶ S ] ((b .fst ≡ W .fst) × (Tags (ev ν E C T b γ) NN × (⟨ (ev ν E C T b γ) ⊨ towerAt Ei Bi (NN f0) ⟩♯ × (⟨ (ev ν E C T b γ) ⊨ closedAt Ci ⟩♯ × (⟨ (ev ν E C T b γ) ⊨ domAt Ti Ci ⟩♯ × (pr ((lookup x γ) .fst) ((lookup y γ) .fst) ∈ᵗ T .fst × ⟨ (ev ν E C T b γ) ⊨ tableAt Ti Bi Ci Ei NN ⟩♯))))))))))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (pin : Formula S (14 + n)) (W : S)
           (x y : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
    graphOn-in : ((ν : Fin 10 → S) (E C T b : S) → b .fst ≡ W .fst
                   → ⟨ ev ν E C T b γ ⊨ pin ⟩♯)
               → ∥ GraphWitOn W x y γ ∥♯[ ℓ ] → ⟨ γ ⊨ satGraphOn pin x y ⟩♯
    graphOn-in rd = map♯
      (λ { (ν , (E , (C , (T , (b , (eb , (tg , (hE , (hc , (hd , (ha , h12))))))))))) →
          ν f9
        , ∣ ν f8 , ∣ ν f7 , ∣ ν f6 , ∣ ν f5 , ∣ ν f4
        , ∣ ν f3 , ∣ ν f2 , ∣ ν f1 , ∣ ν f0 , ∣ E , ∣ C , ∣ T , ∣ b
        , ( rd ν E C T b eb
          , ( nums-in ν E C T b γ tg
          , ( hE
          , ( hc
          , ( hd
          , ( subst ⟨_⟩♯
                (sym (appAt-adequate Ti (sh14 x) (sh14 y) (ev ν E C T b γ))) ha
            , h12 ))))))
          ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ })
    graphOn-out : ((ν : Fin 10 → S) (E C T b : S)
                    → ⟨ ev ν E C T b γ ⊨ pin ⟩♯ → b .fst ≡ W .fst)
                → ⟨ γ ⊨ satGraphOn pin x y ⟩♯ → ∥ GraphWitOn W x y γ ∥♯[ ℓ ]
    graphOn-out rd h = bind♯ h (λ { (n9 , h9) →
      bind♯ h9 (λ { (n8 , h8) →
      bind♯ h8 (λ { (n7 , h7) →
      bind♯ h7 (λ { (n6 , h6) →
      bind♯ h6 (λ { (n5 , h5) →
      bind♯ h5 (λ { (n4 , h4) →
      bind♯ h4 (λ { (n3 , h3) →
      bind♯ h3 (λ { (n2 , h2) →
      bind♯ h2 (λ { (n1 , h1) →
      bind♯ h1 (λ { (n0 , h0) →
      bind♯ h0 (λ { (E , hE') →
      bind♯ hE' (λ { (C , hC') →
      bind♯ hC' (λ { (T , hT') →
      map♯ (λ { (b , (hpin , (hnum , (hE , (hc , (hd , (ha , h12))))))) →
        let ν : Fin 10 → S
            ν = ν' n0 n1 n2 n3 n4 n5 n6 n7 n8 n9
        in ν , (E , (C , (T , (b , (rd ν E C T b hpin
           , ( nums-out ν E C T b γ hnum
           , ( hE
           , ( hc
           , ( hd
           , ( subst ⟨_⟩♯ (appAt-adequate Ti (sh14 x) (sh14 y) (ev ν E C T b γ)) ha
             , h12 )))))))))) })
        hT' }) }) }) }) }) }) }) }) }) }) }) }) })
      where
      ν' : S → S → S → S → S → S → S → S → S → S → Fin 10 → S
      ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 zero = a0
      ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc zero) = a1
      ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc zero)) = a2
      ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc zero))) = a3
      ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc zero)))) = a4
      ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc (suc zero))))) = a5
      ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc (suc (suc zero)))))) = a6
      ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc (suc (suc (suc zero))))))) = a7
      ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = a8
      ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = a9
```

</div>
</details>

```agda
GraphWitAt : ∀ {n} → Fin n → Fin n → Fin n → Vec S n → Type (ℓ-suc ℓ)
GraphWitAt B x y γ = GraphWitOn (lookup B γ) x y γ
opaque
  satGraphAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  satGraphAt B x y = satGraphOn (var Bi ≐ var (sh14 B)) x y
opaque
  unfolding satGraphAt
  graphAt-in : ∀ {n} (B x y : Fin n) (γ : Vec S n)
             → ∥ GraphWitAt B x y γ ∥♯[ ℓ ] → ⟨ γ ⊨ satGraphAt B x y ⟩♯
  graphAt-in B x y γ =
    graphOn-in (var Bi ≐ var (sh14 B)) (lookup B γ) x y γ (λ _ _ _ _ _ e → e)
  graphAt-out : ∀ {n} (B x y : Fin n) (γ : Vec S n)
              → ⟨ γ ⊨ satGraphAt B x y ⟩♯ → ∥ GraphWitAt B x y γ ∥♯[ ℓ ]
  graphAt-out B x y γ =
    graphOn-out (var Bi ≐ var (sh14 B)) (lookup B γ) x y γ (λ _ _ _ _ _ h → h)
opaque
  satGraph : S → Formula S 2
  satGraph B = satGraphOn (var Bi ≐ con B) (suc zero) zero
GraphWit : (B x y : S) → Type (ℓ-suc ℓ)
GraphWit B x y = GraphWitOn B (suc zero) zero (y ∷ x ∷ [])
opaque
  unfolding satGraph
  graph-in : (B x y : S) → ∥ GraphWit B x y ∥♯[ ℓ ] → ⟨ (y ∷ x ∷ []) ⊨ satGraph B ⟩♯
  graph-in B x y =
    graphOn-in (var Bi ≐ con B) B (suc zero) zero (y ∷ x ∷ []) (λ _ _ _ _ _ e → e)
  graph-out : (B x y : S) → ⟨ (y ∷ x ∷ []) ⊨ satGraph B ⟩♯ → ∥ GraphWit B x y ∥♯[ ℓ ]
  graph-out B x y =
    graphOn-out (var Bi ≐ con B) B (suc zero) zero (y ∷ x ∷ []) (λ _ _ _ _ _ h → h)
```
