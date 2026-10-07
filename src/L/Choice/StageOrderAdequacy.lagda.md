```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Adequacy of the stage-order description
<!--zh-->
# 层序描述的充分性
<!--ja-->
# 段階順序の記述の妥当性
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter turns the stage orders into formulas of the language of sets: it describes the birth ordinal of a set (`BirthAt`{.Agda}), the set of codes attached to a carrier (`CodesAt`{.Agda}) and the comparison rule of the stage order, and proves that each description is adequate for its meaning in the host language. The comparison inside a single birth stage is left as a parameter of the module `Ordered`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把各层的序翻译成集合论语言的公式：描述集合的诞生序数 (`BirthAt`{.Agda})、随载体变化的码集 (`CodesAt`{.Agda}) 以及层序的比较规则，并证明每条描述对于其在宿主语言中的含义都是充分的。固定诞生层内部的比较留作模块 `Ordered`{.Agda} 的参数。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、段階順序を集合論の言語の論理式に翻訳する。集合の誕生順序数 (`BirthAt`{.Agda})、台とともに動くコードの集合 (`CodesAt`{.Agda})、段階順序の比較の規則を記述し、各記述がホスト言語での意味に対して妥当であることを証明する。固定された誕生段階の内部での比較は、モジュール `Ordered`{.Agda} の引数として残される。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.StageOrderAdequacy {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( null⊥; Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; ¬̇_; ∃̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; Path♯; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫ )
open import V.Constructions {ℓ} Ωr using ( sucV; #_; ∈sucV→ )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; Lset; IsOrd; isPropIsOrd; Lset-mono; Lset→isL; 𝒟ₒ )
open import L.Ordinal {ℓ} Ωr using ( suc-ord; mem-ord )
open import L.Ordinal.Linear {ℓ} Ωr using ( ord-tri )
open import L.Ordinal.Stages {ℓ} Ωr using ( suc∈or≡ )
open import L.Axioms.Basic {ℓ} Ωr using ( Lset-suc; LsetS; 𝒟ₒS; extensionalL )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem; stage-earliest )
open import L.Choice.FirstIntersectionStage {ℓ} Ωr using ( ord-suc-inj )
open import L.Choice.StageOrders {ℓ} Ωr
  using ( birth; birth-ord; birth-suc; birth-mem; birth-stage; birth-proof
        ; Mem; New; relOf; carry; Under; stepAt; OrderData
        ; orderData; orderData-step; famStep-rel; orderAt; module Family )
open import L.Coding.Model {ℓ} Ωr using ( prAtL; prAtL-adequate )
open import L.Coding.Expressions {ℓ} Ωr using ( extAt; extAt-in; extAt-out; extAt-in-both )
open import L.Coding.HierarchySequence {ℓ} Ωr using ( LsetGraphAt )
open import L.Coding.DefinablePowerSet {ℓ} Ωr using ( DefAt; DefAt-stage )
open import L.Coding.CodeSet {ℓ} Ωr
  using ( arityNumAtL; arityNumAtL-in; arityNumAtL-out; hasWitnessAt
        ; witnessAt-in; witnessAt-out; keyS; codeS
        ; AllCodes; AllCodes-in; AllCodes-out; IsKeyOverAny )
open import L.Hierarchy {ℓ} Ωr using ( Lset-only; Lset-defines )
open import L.Choice.OrderTable {ℓ} Ωr
  using ( Ordering; strict; Related; IsRel; Values; Entries
        ; related-in; related-elim; module Described )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ ; ⟦_⟧ᵐ to ⟦_⟧ )
```

```agda
sh2 : ∀ {n} → Fin n → Fin (suc (suc n))
sh2 i = suc (suc i)

sh3 : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
sh3 i = suc (suc (suc i))

private
  sh4 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc n))))
  sh4 i = suc (suc (suc (suc i)))

  tm4 : ∀ {n} → Term S n → Term S (suc (suc (suc (suc n))))
  tm4 (con k) = con k
  tm4 (var i) = var (sh4 i)

  tm4-val : ∀ {n} (t : Term S n) (a b c d : S) (γ : Vec S n)
          → ⟦ tm4 t ⟧ (d ∷ c ∷ b ∷ a ∷ γ) ≡ ⟦ t ⟧ γ
  tm4-val (con k) a b c d γ = refl
  tm4-val (var i) a b c d γ = refl

opaque
  towerS : (β : V♯) → IsOrd β → S
  towerS β ob = LsetS β ob

  towerS-fst : (β : V♯) (ob : IsOrd β) → (towerS β ob) .fst ≡ Lset β
  towerS-fst β ob = refl

  powS : (β : V♯) → IsOrd β → S
  powS β ob = 𝒟ₒS β ob

  powS-fst : (β : V♯) (ob : IsOrd β) → (powS β ob) .fst ≡ 𝒟ₒ (Lset β)
  powS-fst β ob = refl
```

```agda
BirthAt : ∀ {n} → Fin n → Fin n → Formula S n
BirthAt b x =
  ∃̇ ( LsetGraphAt zero (suc b)
    ∧̇ ( ¬̇ (var (suc x) ∈̇ var zero)
      ∧̇ ∃̇ ( DefAt zero (suc zero) ∧̇ (var (sh2 x) ∈̇ var zero) ) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (b x : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    β : V♯
    β = (lookup b γ) .fst

    z : S
    z = lookup x γ

    Inner : S → Type (ℓ-suc ℓ)
    Inner c = Σ[ d ∶ S ]
      ( ⟨ (d ∷ c ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯ × z .fst ∈ᵗ d .fst )

    Outer : S → Type (ℓ-suc ℓ)
    Outer c = ⟨ (c ∷ γ) ⊨ LsetGraphAt zero (suc b) ⟩♯
            × ( (z .fst ∈ᵗ c .fst → Lift {j = ℓ-suc ℓ} ⊥₀) × ∥ Inner c ∥♯[ ℓ ] )

    decideBirth : IsOrd β → z .fst ∈ᵗ 𝒟ₒ (Lset β)
                → (z .fst ∈ᵗ Lset β → ⊥₀)
                → β ≡ birth (z .fst) (z .snd)
    decideBirth ob hin hout = rec♯ (Path♯ β (birth (z .fst) (z .snd)))
      (nullPath β (birth (z .fst) (z .snd))) go
      (ord-tri (sucV β) (suc-ord ob)
               (stage (z .fst) (z .snd))
               (stage-ord (z .fst) (z .snd)))
      where
      mem : z .fst ∈ᵗ Lset (sucV β)
      mem = subst (λ u → z .fst ∈ᵗ u) (sym (Lset-suc β)) hin

      early : stage (z .fst) (z .snd) ∈ᵗ sucV β → ⊥₀
      early h = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (⊎-rec below same t)) (∈sucV→ h) .lower
        where
        below : stage (z .fst) (z .snd) ∈ᵗ β → ⊥₀
        below k = hout
          (Lset-mono {α = β} {β = stage (z .fst) (z .snd)} k
            {x = z .fst} (stage-mem (z .fst) (z .snd)))
        same : stage (z .fst) (z .snd) ≡ β → ⊥₀
        same e = hout (subst (λ u → z .fst ∈ᵗ Lset u) e
          (stage-mem (z .fst) (z .snd)))

      go : (sucV β ∈ᵗ stage (z .fst) (z .snd))
         ⊎ ((sucV β ≡ stage (z .fst) (z .snd)) ⊎ (stage (z .fst) (z .snd) ∈ᵗ sucV β))
         → β ≡ birth (z .fst) (z .snd)
      go (inl h) = ⊥₀-rec
        (stage-earliest (z .fst) (z .snd) (sucV β) (suc-ord ob) mem h)
      go (inr (inl e)) = ord-suc-inj β (birth (z .fst) (z .snd)) ob
        (e ∙ sym (birth-suc (z .fst) (z .snd)))
      go (inr (inr h)) = ⊥₀-rec (early h)

  BirthAt-out : ⟨ γ ⊨ BirthAt b x ⟩♯ → IsOrd β → β ≡ birth (z .fst) (z .snd)
  BirthAt-out h ob =
    rec♯ (Path♯ β (birth (z .fst) (z .snd))) (nullPath β (birth (z .fst) (z .snd)))
      atCarrier h
    where
    atInner : (c : S) → ⟨ (c ∷ γ) ⊨ LsetGraphAt zero (suc b) ⟩♯
            → (z .fst ∈ᵗ c .fst → ⊥₀)
            → Inner c → β ≡ birth (z .fst) (z .snd)
    atInner c hg hn (d , (hd , hm)) = decideBirth ob
      (subst (λ u → z .fst ∈ᵗ u) qd hm)
      (λ k → hn (subst (λ u → z .fst ∈ᵗ u) (sym qc) k))
      where
      qc : c .fst ≡ Lset β
      qc = Lset-only zero (suc b) (c ∷ γ) hg ob
      qd : d .fst ≡ 𝒟ₒ (Lset β)
      qd = subst ⟨_⟩♯ (DefAt-stage β ob zero (suc zero) (d ∷ c ∷ γ) qc) hd

    atCarrier : Σ[ c ∶ S ] Outer c → β ≡ birth (z .fst) (z .snd)
    atCarrier s =
      rec♯ (Path♯ β (birth (z .fst) (z .snd))) (nullPath β (birth (z .fst) (z .snd)))
        (atInner (s .fst) (s .snd .fst) (λ k → lower (s .snd .snd .fst k)))
        (s .snd .snd .snd)

  BirthAt-in : IsOrd β → β ≡ birth (z .fst) (z .snd) → ⟨ γ ⊨ BirthAt b x ⟩♯
  BirthAt-in ob e = ∣ towerS β ob
    , (hg , (hn , ∣ powS β ob , (hd , hm) ∣♯)) ∣♯
    where
    hg : ⟨ (towerS β ob ∷ γ) ⊨ LsetGraphAt zero (suc b) ⟩♯
    hg = Lset-defines zero (suc b) (towerS β ob ∷ γ) ob (towerS-fst β ob)

    hn : z .fst ∈ᵗ (towerS β ob) .fst → Lift {j = ℓ-suc ℓ} ⊥₀
    hn k = lift (stage-earliest (z .fst) (z .snd) β ob
      (subst (λ u → z .fst ∈ᵗ u) (towerS-fst β ob) k)
      (subst (λ u → u ∈ᵗ stage (z .fst) (z .snd)) (sym e)
        (birth-stage (z .fst) (z .snd))))

    hd : ⟨ (powS β ob ∷ towerS β ob ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯
    hd = subst ⟨_⟩♯
      (sym (DefAt-stage β ob zero (suc zero)
              (powS β ob ∷ towerS β ob ∷ γ) (towerS-fst β ob)))
      (powS-fst β ob)

    hm : z .fst ∈ᵗ (powS β ob) .fst
    hm = subst (λ u → z .fst ∈ᵗ u) (sym (powS-fst β ob))
      (subst (λ u → z .fst ∈ᵗ u) (Lset-suc β)
        (subst (λ u → z .fst ∈ᵗ Lset (sucV u)) (sym e)
          (birth-mem (z .fst) (z .snd))))
```

</div>
</details>

```agda
isCodeAnyAt : ∀ {n} → Fin n → Fin n → Formula S n
isCodeAnyAt c w = arityNumAtL c ∧̇ hasWitnessAt w c
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  codeAnyAt-in : ∀ {n k} (c w : Fin n) (γ : Vec S n)
               → (lookup w γ) .fst ≡ A .fst
               → (ψ : Formula ⟪ A .fst ⟫ k) → (lookup c γ) .fst ≡ (keyS A ψ) .fst
               → ⟨ γ ⊨ isCodeAnyAt c w ⟩♯
  codeAnyAt-in {k = k} c w γ qw ψ qc =
    arityNumAtL-in c γ k (codeS A ψ) qc , witnessAt-in A w c γ ψ qw qc

  codeAnyAt-out : ∀ {n} (c w : Fin n) (γ : Vec S n)
                → (lookup w γ) .fst ≡ A .fst
                → ⟨ γ ⊨ isCodeAnyAt c w ⟩♯
                → ⟨ IsKeyOverAny A (lookup c γ) ⟩♯
  codeAnyAt-out c w γ qw (hk , hw) =
    recΩ (IsKeyOverAny A (lookup c γ)) step (arityNumAtL-out c γ hk)
    where
    step : Σ[ m ∶ ℕ ] Σ[ z ∶ S ] ((lookup c γ) .fst ≡ pr (# m) (z .fst))
         → ⟨ IsKeyOverAny A (lookup c γ) ⟩♯
    step s = map♯ (λ t → s .fst , (t .fst , t .snd))
      (witnessAt-out A w c γ qw hw (s .fst) (s .snd .fst) (s .snd .snd))
```

</div>
</details>

```agda
CodesAt : ∀ {n} → Fin n → Fin n → Formula S n
CodesAt c w = extAt c (isCodeAnyAt zero (suc w))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) {n : ℕ} (c w : Fin n) (γ : Vec S n)
         (qw : (lookup w γ) .fst ≡ A .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  CodesAt-out : ⟨ γ ⊨ CodesAt c w ⟩♯ → lookup c γ ≡ AllCodes A
  CodesAt-out h = extensionalL step
    where
    toCode : (x : S) → ⟨ IsKeyOverAny A x ⟩♯
           → ⟨ (x ∷ γ) ⊨ isCodeAnyAt zero (suc w) ⟩♯
    toCode x = recΩ ((x ∷ γ) ⊨ isCodeAnyAt zero (suc w))
      (λ s → codeAnyAt-in A {k = s .fst} zero (suc w) (x ∷ γ) qw (s .snd .fst) (s .snd .snd))

    step : (x : S) → (x ∈ˢ lookup c γ) ≡ (x ∈ˢ AllCodes A)
    step x = hProp♯≡
      (λ hx → AllCodes-in A x
        (codeAnyAt-out A zero (suc w) (x ∷ γ) qw
          (extAt-out c (isCodeAnyAt zero (suc w)) γ h x hx)))
      (λ hx → extAt-in c (isCodeAnyAt zero (suc w)) γ h x
        (toCode x (AllCodes-out A x hx)))

  CodesAt-in : lookup c γ ≡ AllCodes A → ⟨ γ ⊨ CodesAt c w ⟩♯
  CodesAt-in q = extAt-in-both c (isCodeAnyAt zero (suc w)) γ into back
    where
    into : (x : S) → x .fst ∈ᵗ (lookup c γ) .fst
         → ⟨ (x ∷ γ) ⊨ isCodeAnyAt zero (suc w) ⟩♯
    into x hx = recΩ ((x ∷ γ) ⊨ isCodeAnyAt zero (suc w))
      (λ s → codeAnyAt-in A {k = s .fst} zero (suc w) (x ∷ γ) qw (s .snd .fst) (s .snd .snd))
      (AllCodes-out A x (subst (λ u → x .fst ∈ᵗ u .fst) q hx))

    back : (x : S) → ⟨ (x ∷ γ) ⊨ isCodeAnyAt zero (suc w) ⟩♯
         → x .fst ∈ᵗ (lookup c γ) .fst
    back x hx = subst (λ u → x .fst ∈ᵗ u .fst) (sym q)
      (AllCodes-in A x (codeAnyAt-out A zero (suc w) (x ∷ γ) qw hx))
```

</div>
</details>

```agda
stepOrder : (δ : V♯) → IsOrd δ → OrderData (New δ)
stepOrder δ oδ = stepAt δ (carry (Lset δ) (orderAt δ oδ))

stepMoved : (δ δ' : V♯) (e : δ ≡ δ') (o : IsOrd δ) (o' : IsOrd δ') (x y : V♯)
          → Under δ (stepOrder δ o) x y → Under δ' (stepOrder δ' o') x y
stepMoved δ δ' e o o' x y =
  subst (λ p → Under (p .fst) (stepOrder (p .fst) (p .snd)) x y)
    (Σ≡Prop isPropIsOrd {u = δ , o} {v = δ' , o'} e)

bornIn : (α : V♯) → IsOrd α → (x : V♯) (p : ⟨ isL x ⟩)
       → birth x p ∈ᵗ α → x ∈ᵗ Lset α
bornIn α oα x p h = recΩ (x ∈ Lset α) reach
  (suc∈or≡ (birth x p) α (birth-ord x p) oα h)
  where
  reach : (sucV (birth x p) ∈ᵗ α) ⊎ (sucV (birth x p) ≡ α) → x ∈ᵗ Lset α
  reach (inl k) = Lset-mono {α = α} {β = sucV (birth x p)} k
    {x = x} (birth-mem x p)
  reach (inr e) = subst (λ w → x ∈ᵗ Lset w) e (birth-mem x p)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (α : V♯) (oα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private module Fam = Family α (λ δ _ → orderData δ) oα

  memberL : (a : Mem (Lset α)) → ⟨ isL (a .fst) ⟩
  memberL a = Lset→isL α oα (a .fst) (a .snd)

  bornOf : (a : Mem (Lset α)) → V♯
  bornOf a = birth (a .fst) (memberL a)

  bornMem : (a : Mem (Lset α)) → bornOf a ∈ᵗ α
  bornMem a = Fam.bornAt a .snd

  order-unfold : (a b : Mem (Lset α))
               → ⟨ Ordering α oα a b ⟩♯
               ≡ ∥ ( (bornOf a ∈ᵗ bornOf b)
                   ⊎ ( (bornOf b ≡ bornOf a)
                     × Under (bornOf a) (stepOrder (bornOf a)
                         (mem-ord {A = α} oα (bornOf a) (bornMem a)))
                         (a .fst) (b .fst) ) ) ∥♯[ ℓ ]
  order-unfold a b = cong (λ z → ⟨ z oα .fst a b ⟩♯) (orderData-step α)
    ∙ cong (λ R → ⟨ R a b ⟩♯) (famStep-rel α (λ δ _ → orderData δ) oα)
```

</div>
</details>

```agda
opaque
  memS : (α : V♯) (oα : IsOrd α) → Mem (Lset α) → S
  memS α oα a = a .fst , memberL α oα a

  memS-fst : (α : V♯) (oα : IsOrd α) (a : Mem (Lset α))
           → (memS α oα a) .fst ≡ a .fst
  memS-fst α oα a = refl

  bornS : (α : V♯) (oα : IsOrd α) → ⟨ isL α ⟩ → Mem (Lset α) → S
  bornS α oα pα a = bornOf α oα a
                  , isL-trans {x = α} {y = bornOf α oα a} (bornMem α oα a) pα

  bornS-fst : (α : V♯) (oα : IsOrd α) (pα : ⟨ isL α ⟩) (a : Mem (Lset α))
            → (bornS α oα pα a) .fst ≡ bornOf α oα a
  bornS-fst α oα pα a = refl

  bornS-birth : (α : V♯) (oα : IsOrd α) (pα : ⟨ isL α ⟩) (a : Mem (Lset α))
              → (bornS α oα pα a) .fst
              ≡ birth ((memS α oα a) .fst) ((memS α oα a) .snd)
  bornS-birth α oα pα a = refl
```

```agda
StpFo : Type (ℓ-suc ℓ)
StpFo = ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n

StpOut StpIn : StpFo → Type (ℓ-suc ℓ)
StpOut Stp = ∀ {n} (d f u v : Fin n) (γ : Vec S n) (od : IsOrd ((lookup d γ) .fst))
           → ((r : S) → pr ((lookup d γ) .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
              → IsRel ((lookup d γ) .fst) r)
           → ⟨ γ ⊨ Stp d f u v ⟩♯
           → ∥ Under ((lookup d γ) .fst) (stepOrder ((lookup d γ) .fst) od)
                 ((lookup u γ) .fst) ((lookup v γ) .fst) ∥♯[ ℓ ]
StpIn Stp = ∀ {n} (d f u v : Fin n) (γ : Vec S n) (od : IsOrd ((lookup d γ) .fst))
          → (r : S) → pr ((lookup d γ) .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
          → IsRel ((lookup d γ) .fst) r
          → Under ((lookup d γ) .fst) (stepOrder ((lookup d γ) .fst) od)
              ((lookup u γ) .fst) ((lookup v γ) .fst)
          → ⟨ γ ⊨ Stp d f u v ⟩♯
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Ordered (Stp : StpFo) (stp-out : StpOut Stp) (stp-in : StpIn Stp) where
```
</summary>
<div class="submodule-fold-content">

```agda
  OrdBody : ∀ {n} → Term S n → Fin n → Formula S (suc (suc (suc (suc n))))
  OrdBody tb f =
      BirthAt (suc zero) (sh3 zero)
    ∧̇ ( BirthAt zero (sh2 zero)
      ∧̇ ( (var (suc zero) ∈̇ tm4 tb)
        ∧̇ ( (var zero ∈̇ tm4 tb)
          ∧̇ ( (var (suc zero) ∈̇ var zero)
            ∨̇ ( (var zero ≐ var (suc zero))
              ∧̇ Stp (suc zero) (sh4 f) (sh3 zero) (sh2 zero) ) ) ) ) )

  opaque
    CondCore : ∀ {n} → Fin n → Term S n → Fin n → Formula S n
    CondCore z tb f =
      ∃̇ ( ∃̇ ( prAtL (sh2 z) (suc zero) zero ∧̇ ∃̇ (∃̇ (OrdBody tb f)) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (z : Fin n) (tb : Term S n) (f : Fin n) (γ : Vec S n)
           (oα : IsOrd ((⟦ tb ⟧ γ) .fst))
           (vals : Values (lookup f γ) ((⟦ tb ⟧ γ) .fst))
           (ents : Entries (lookup f γ) ((⟦ tb ⟧ γ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      α : V♯
      α = (⟦ tb ⟧ γ) .fst

      shift : (u v du dv : S) → ⟦ tm4 tb ⟧ (dv ∷ du ∷ v ∷ u ∷ γ) ≡ ⟦ tb ⟧ γ
      shift u v du dv = tm4-val tb u v du dv γ

      value : (d : S) → d .fst ∈ᵗ α → (G : Ω♯ ℓ)
            → ((r : S) → pr (d .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
               → IsRel (d .fst) r → ⟨ G ⟩♯)
            → ⟨ G ⟩♯
      value d hd G k = recΩ G
        (λ s → k (s .fst) (s .snd) (vals d (s .fst) hd (s .snd))) (ents d hd)

      Deep : (u v du : S) → S → Type (ℓ-suc ℓ)
      Deep u v du dv = ⟨ (dv ∷ du ∷ v ∷ u ∷ γ) ⊨ OrdBody tb f ⟩♯

    opaque
      unfolding CondCore

      CondCore-out : ⟨ γ ⊨ CondCore z tb f ⟩♯ → ⟨ Related α ((lookup z γ) .fst) ⟩♯
      CondCore-out = recΩ Goal λ s →
        recΩ Goal (λ t → recΩ Goal (λ w →
          recΩ Goal (λ x → atDeep (s .fst) (t .fst) (w .fst) (x .fst) (t .snd .fst) (x .snd))
            (w .snd)) (t .snd .snd)) (s .snd)
        where
        Goal : Ω♯ ℓ
        Goal = Related α ((lookup z γ) .fst)

        atDeep : (u v du dv : S)
               → ⟨ (v ∷ u ∷ γ) ⊨ prAtL (sh2 z) (suc zero) zero ⟩♯
               → Deep u v du dv → ⟨ Goal ⟩♯
        atDeep u v du dv hp (hbu , (hbv , (hmu₀ , (hmv₀ , hcmp)))) =
          subst (λ w → ⟨ Related α w ⟩♯) (sym qz)
            (recΩ (Related α (pr (u .fst) (v .fst))) atCase hcmp)
          where
          qz : (lookup z γ) .fst ≡ pr (u .fst) (v .fst)
          qz = subst ⟨_⟩♯ (prAtL-adequate (sh2 z) (suc zero) zero (v ∷ u ∷ γ)) hp

          hmu : du .fst ∈ᵗ α
          hmu = subst (λ w → du .fst ∈ᵗ w .fst) (shift u v du dv) hmu₀

          hmv : dv .fst ∈ᵗ α
          hmv = subst (λ w → dv .fst ∈ᵗ w .fst) (shift u v du dv) hmv₀

          odu : IsOrd (du .fst)
          odu = mem-ord {A = α} oα (du .fst) hmu

          odv : IsOrd (dv .fst)
          odv = mem-ord {A = α} oα (dv .fst) hmv

          qu : du .fst ≡ birth (u .fst) (u .snd)
          qu = BirthAt-out (suc zero) (sh3 zero) ((dv ∷ du ∷ v ∷ u ∷ γ)) hbu odu

          qv : dv .fst ≡ birth (v .fst) (v .snd)
          qv = BirthAt-out zero (sh2 zero) ((dv ∷ du ∷ v ∷ u ∷ γ)) hbv odv

          a : Mem (Lset α)
          a = u .fst , bornIn α oα (u .fst) (u .snd)
                (subst (λ w → w ∈ᵗ α) qu hmu)

          c : Mem (Lset α)
          c = v .fst , bornIn α oα (v .fst) (v .snd)
                (subst (λ w → w ∈ᵗ α) qv hmv)

          qa : bornOf α oα a ≡ du .fst
          qa = birth-proof (u .fst) (memberL α oα a) (u .snd) ∙ sym qu

          qc : bornOf α oα c ≡ dv .fst
          qc = birth-proof (v .fst) (memberL α oα c) (v .snd) ∙ sym qv

          fill : relOf (orderAt α oα) a c → ⟨ Related α (pr (u .fst) (v .fst)) ⟩♯
          fill = related-in α oα a c

          atCase : (du .fst ∈ᵗ dv .fst)
                 ⊎ ( (dv .fst ≡ du .fst)
                   × ⟨ (dv ∷ du ∷ v ∷ u ∷ γ) ⊨ Stp (suc zero) (sh4 f) (sh3 zero) (sh2 zero) ⟩♯ )
                 → ⟨ Related α (pr (u .fst) (v .fst)) ⟩♯
          atCase (inl h) = fill (transport (sym (order-unfold α oα a c))
            ∣ inl (subst2 (λ p q → p ∈ᵗ q) (sym qa) (sym qc) h) ∣♯)
          atCase (inr (e , hs)) = recΩ (Related α (pr (u .fst) (v .fst))) atUnder
            (stp-out (suc zero) (sh4 f) (sh3 zero) (sh2 zero)
              ((dv ∷ du ∷ v ∷ u ∷ γ)) odu (λ r hr → vals du r hmu hr) hs)
            where
            atUnder : Under (du .fst) (stepOrder (du .fst) odu) (u .fst) (v .fst)
                    → ⟨ Related α (pr (u .fst) (v .fst)) ⟩♯
            atUnder und = fill (transport (sym (order-unfold α oα a c))
              ∣ inr (qc ∙ e ∙ sym qa
                , stepMoved (du .fst) (bornOf α oα a) (sym qa) odu
                    (mem-ord {A = α} oα (bornOf α oα a) (bornMem α oα a))
                    (u .fst) (v .fst) und) ∣♯)

      CondCore-in : ⟨ Related α ((lookup z γ) .fst) ⟩♯ → ⟨ γ ⊨ CondCore z tb f ⟩♯
      CondCore-in = related-elim α ((lookup z γ) .fst) (γ ⊨ CondCore z tb f) atRel
        where
        atRel : (o : IsOrd α) (a c : Mem (Lset α))
              → (lookup z γ) .fst ≡ pr (a .fst) (c .fst)
              → ⟨ Ordering α o a c ⟩♯ → ⟨ γ ⊨ CondCore z tb f ⟩♯
        atRel o a c q hord =
          value (bornS α oα pα a) hmu (γ ⊨ CondCore z tb f) atValue
          where
          pα : ⟨ isL α ⟩
          pα = (⟦ tb ⟧ γ) .snd

          u v du dv : S
          u = memS α oα a
          v = memS α oα c
          du = bornS α oα pα a
          dv = bornS α oα pα c

          hmu : du .fst ∈ᵗ α
          hmu = subst (λ w → w ∈ᵗ α) (sym (bornS-fst α oα pα a))
            (bornMem α oα a)

          hmv : dv .fst ∈ᵗ α
          hmv = subst (λ w → w ∈ᵗ α) (sym (bornS-fst α oα pα c))
            (bornMem α oα c)

          odu : IsOrd (du .fst)
          odu = mem-ord {A = α} oα (du .fst) hmu

          odv : IsOrd (dv .fst)
          odv = mem-ord {A = α} oα (dv .fst) hmv

          cmp : ∥ ( (bornOf α oα a ∈ᵗ bornOf α oα c)
                  ⊎ ( (bornOf α oα c ≡ bornOf α oα a)
                    × Under (bornOf α oα a) (stepOrder (bornOf α oα a)
                        (mem-ord {A = α} oα (bornOf α oα a) (bornMem α oα a)))
                        (a .fst) (c .fst) ) ) ∥♯[ ℓ ]
          cmp = transport (order-unfold α oα a c)
            (strict α oα a c (subst (λ o' → ⟨ Ordering α o' a c ⟩♯)
              (isPropIsOrd α o oα) hord))

          hp : ⟨ (v ∷ u ∷ γ) ⊨ prAtL (sh2 z) (suc zero) zero ⟩♯
          hp = subst ⟨_⟩♯
            (sym (prAtL-adequate (sh2 z) (suc zero) zero (v ∷ u ∷ γ)))
            (q ∙ cong₂ pr (sym (memS-fst α oα a)) (sym (memS-fst α oα c)))

          hbu : ⟨ (dv ∷ du ∷ v ∷ u ∷ γ) ⊨ BirthAt (suc zero) (sh3 zero) ⟩♯
          hbu = BirthAt-in (suc zero) (sh3 zero) (dv ∷ du ∷ v ∷ u ∷ γ) odu
            (bornS-birth α oα pα a)

          hbv : ⟨ (dv ∷ du ∷ v ∷ u ∷ γ) ⊨ BirthAt zero (sh2 zero) ⟩♯
          hbv = BirthAt-in zero (sh2 zero) (dv ∷ du ∷ v ∷ u ∷ γ) odv
            (bornS-birth α oα pα c)

          moved : Under (bornOf α oα a) (stepOrder (bornOf α oα a)
                    (mem-ord {A = α} oα (bornOf α oα a) (bornMem α oα a)))
                    (a .fst) (c .fst)
                → Under (du .fst) (stepOrder (du .fst) odu) (u .fst) (v .fst)
          moved und = subst2 (λ p r → Under (du .fst) (stepOrder (du .fst) odu) p r)
            (sym (memS-fst α oα a)) (sym (memS-fst α oα c))
            (stepMoved (bornOf α oα a) (du .fst) (sym (bornS-fst α oα pα a))
              (mem-ord {A = α} oα (bornOf α oα a) (bornMem α oα a)) odu
              (a .fst) (c .fst) und)

          atValue : (r : S) → pr (du .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
                  → IsRel (du .fst) r → ⟨ γ ⊨ CondCore z tb f ⟩♯
          atValue r hr hrel = ∣ u , ∣ v , (hp , ∣ du , ∣ dv
            , (hbu , (hbv , (hmu₀ , (hmv₀ , side)))) ∣♯ ∣♯) ∣♯ ∣♯
            where
            hmu₀ : du .fst ∈ᵗ (⟦ tm4 tb ⟧ (dv ∷ du ∷ v ∷ u ∷ γ)) .fst
            hmu₀ = subst (λ w → du .fst ∈ᵗ w .fst) (sym (shift u v du dv)) hmu

            hmv₀ : dv .fst ∈ᵗ (⟦ tm4 tb ⟧ (dv ∷ du ∷ v ∷ u ∷ γ)) .fst
            hmv₀ = subst (λ w → dv .fst ∈ᵗ w .fst) (sym (shift u v du dv)) hmv

            Cmp : Ω♯ ℓ
            Cmp = (dv ∷ du ∷ v ∷ u ∷ γ) ⊨ ( (var (suc zero) ∈̇ var zero)
                     ∨̇ ( (var zero ≐ var (suc zero))
                       ∧̇ Stp (suc zero) (sh4 f) (sh3 zero) (sh2 zero) ) )

            atCmp : ( (bornOf α oα a ∈ᵗ bornOf α oα c)
                    ⊎ ( (bornOf α oα c ≡ bornOf α oα a)
                      × Under (bornOf α oα a) (stepOrder (bornOf α oα a)
                          (mem-ord {A = α} oα (bornOf α oα a) (bornMem α oα a)))
                          (a .fst) (c .fst) ) )
                  → ⟨ Cmp ⟩♯
            atCmp (inl h) = ∣ inl (subst2 (λ p q → p ∈ᵗ q)
              (sym (bornS-fst α oα pα a)) (sym (bornS-fst α oα pα c)) h) ∣♯
            atCmp (inr (e , und)) = ∣ inr
              ( bornS-fst α oα pα c ∙ e ∙ sym (bornS-fst α oα pα a)
              , stp-in (suc zero) (sh4 f) (sh3 zero) (sh2 zero)
                  (dv ∷ du ∷ v ∷ u ∷ γ) odu r hr hrel (moved und) ) ∣♯

            side : ⟨ Cmp ⟩♯
            side = recΩ Cmp atCmp cmp

      CondCore-spec : (γ ⊨ CondCore z tb f) ≡ Related α ((lookup z γ) .fst)
      CondCore-spec = hProp♯≡ CondCore-out CondCore-in
```

</div>
</details>

```agda
  Cond : ∀ {n} → Fin n → Fin n → Formula S (suc n)
  Cond b f = CondCore zero (var (suc b)) (suc f)

  Cond₀ : S → S → Formula S 1
  Cond₀ B F =
    ∃̇ ( (var zero ≐ con F) ∧̇ CondCore (suc zero) (con B) zero )

  cond-spec : ∀ {n} (b f : Fin n) (γ : Vec S n) → IsOrd ((lookup b γ) .fst)
            → Values (lookup f γ) ((lookup b γ) .fst)
            → Entries (lookup f γ) ((lookup b γ) .fst)
            → (z : S) → ((z ∷ γ) ⊨ Cond b f) ≡ Related ((lookup b γ) .fst) (z .fst)
  cond-spec b f γ ob vals ents z =
    CondCore-spec zero (var (suc b)) (suc f) (z ∷ γ) ob vals ents
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (B F : S) (oB : IsOrd (B .fst))
           (vals : Values F (B .fst)) (ents : Entries F (B .fst)) (z : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      Held : S → Type (ℓ-suc ℓ)
      Held c = (c .fst ≡ F .fst)
             × ⟨ (c ∷ z ∷ []) ⊨ CondCore (suc zero) (con B) zero ⟩♯

    cond₀-out : ⟨ (z ∷ []) ⊨ Cond₀ B F ⟩♯ → ⟨ Related (B .fst) (z .fst) ⟩♯
    cond₀-out = recΩ (Related (B .fst) (z .fst)) atHeld
      where
      atHeld : Σ[ c ∶ S ] Held c → ⟨ Related (B .fst) (z .fst) ⟩♯
      atHeld s =
        CondCore-out (suc zero) (con B) zero (s .fst ∷ z ∷ []) oB
          (λ x r hx hp → vals x r hx
            (subst (λ w → pr (x .fst) (r .fst) ∈ᵗ w) (s .snd .fst) hp))
          (λ x hx → map♯ (λ t → t .fst
              , subst (λ w → pr (x .fst) (t .fst .fst) ∈ᵗ w) (sym (s .snd .fst)) (t .snd))
            (ents x hx))
          (s .snd .snd)

    cond₀-in : ⟨ Related (B .fst) (z .fst) ⟩♯ → ⟨ (z ∷ []) ⊨ Cond₀ B F ⟩♯
    cond₀-in h = ∣ F , (refl
      , CondCore-in (suc zero) (con B) zero (F ∷ z ∷ []) oB vals ents h) ∣♯
```

</div>
</details>

```agda
  cond₀-spec : (B F : S) → IsOrd (B .fst)
             → Values F (B .fst) → Entries F (B .fst)
             → (z : S) → ((z ∷ []) ⊨ Cond₀ B F) ≡ Related (B .fst) (z .fst)
  cond₀-spec B F oB vals ents z =
    hProp♯≡ (cond₀-out B F oB vals ents z) (cond₀-in B F oB vals ents z)

  open Described Cond Cond₀ cond-spec cond₀-spec public
```

</div>
</details>

