```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Well-orders on all stages
<!--zh-->
# 各层上的良序
<!--ja-->
# 各段階上の整列順序
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
For every ordinal, this chapter constructs a strict well-order on the members of the corresponding constructible stage (`orderAt`{.Agda}): sets born at different ordinals are ordered by their birth ordinals, and sets born together by their least names over the common earlier stage. Membership induction assembles the orders of all stages at once. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
对每个序数，本章在相应可构造层的元素上构造严格良序 (`orderAt`{.Agda})：诞生序数不同的集合按诞生序数排序，同时诞生的集合则按共同前层之上的最小名字排序。成员关系归纳同时给出各层的序。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、各順序数について、対応する構成可能段階の要素上の狭義整列順序を構成する (`orderAt`{.Agda})。誕生順序数が異なる集合はそれによって、同時に誕生した集合は共通の前の段階の上での最小の名前によって順序づけられる。所属関係に関する帰納法によって、すべての段階の順序が一度に得られる。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.StageOrders {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null⊥; Ω♯; ⟨_⟩♯; isSetHProp♯; isSheaf; isSheafΠ; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯
        ; ∣_∣♯; rec♯; map♯; bind♯; isSheafHProp♯; isSheafΣnull )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; ∈-irrefl; ∈-induction; ∈-rec; ∈-rec-eq )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ↪-inj )
open import V.Constructions {ℓ} Ωr using ( sucV; self∈sucV )
open import L.Constructible {ℓ} Ωr using ( IsOrd; isL; Lset; Lset→isL )
open import L.Ordinal {ℓ} Ωr using ( mem-ord )
open import L.Ordinal.Linear {ℓ} Ωr using ( ord-tri ) renaming ( Tri to Tri₃ )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem; stage-earliest )
open import L.Axioms.Basic {ℓ} Ωr using ( Lset-suc )
open import L.Choice.FirstIntersectionStage {ℓ} Ωr using ( IsPredOf; predOf; carveAt )
open import L.Choice.FiniteStageOrders {ℓ} Ωr using ( Tri-map )
open import L.Choice.CanonicalNames {ℓ} Ωr using ( module Naming )
open import L.WellOrder.Base {ℓ} using ( Tri; lt; eq; gt; SWO♯; module SWO♯; IsLeast )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Foundations.HLevels using ( isSetΣ; isSetΠ; isSetΠ2 )
```

```agda
theCarve : (x : S) (p : ⟨ isL x ⟩) → Σ[ δ ∶ S ] IsPredOf (stage x p) δ
theCarve x p = predOf (λ σ → x ∈ˢ Lset σ) (stage x p) (stage-ord x p) (stage-earliest x p)
  (carveAt (λ σ → x ∈ˢ Lset σ) (stage x p) x (stage-mem x p) (λ δ hz → hz))

opaque
  birth : (x : S) → ⟨ isL x ⟩ → S
  birth x p = theCarve x p .fst

opaque
  unfolding birth
  birth-ord : (x : S) (p : ⟨ isL x ⟩) → IsOrd (birth x p)
  birth-ord x p = theCarve x p .snd .fst

  birth-suc : (x : S) (p : ⟨ isL x ⟩) → sucV (birth x p) ≡ stage x p
  birth-suc x p = theCarve x p .snd .snd

birth-mem : (x : S) (p : ⟨ isL x ⟩) → x ∈ᵗ Lset (sucV (birth x p))
birth-mem x p = subst (λ w → x ∈ᵗ Lset w) (sym (birth-suc x p)) (stage-mem x p)

birth-stage : (x : S) (p : ⟨ isL x ⟩) → birth x p ∈ᵗ stage x p
birth-stage x p = subst (birth x p ∈ᵗ_) (birth-suc x p) (self∈sucV (birth x p))

birth-proof : (x : S) (p q : ⟨ isL x ⟩) → birth x p ≡ birth x q
birth-proof x p q = cong (birth x) ((isL x) .snd p q)

birth-in : (γ : S) → IsOrd γ → (x : S) (p : ⟨ isL x ⟩) → x ∈ᵗ Lset γ → birth x p ∈ᵗ γ
birth-in γ ordγ x p h = rec♯ ((birth x p ∈ γ) .fst) ((birth x p ∈ γ) .snd) decideIn
  (ord-tri γ ordγ (stage x p) (stage-ord x p))
  where
  decideIn : Tri₃ γ (stage x p) → birth x p ∈ᵗ γ
  decideIn (inl γ∈)       = ⊥₀-rec (stage-earliest x p γ ordγ h γ∈)
  decideIn (inr (inl e))  = subst (birth x p ∈ᵗ_) (sym e) (birth-stage x p)
  decideIn (inr (inr s∈)) = ordγ .fst (birth-stage x p) s∈
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {A : Type (ℓ-suc ℓ)} (R : A → A → Ω♯ ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    _<_ : A → A → Type (ℓ-suc ℓ)
    a < b = ⟨ R a b ⟩♯

  IsSWO : Type (ℓ-suc ℓ)
  IsSWO = ((a b : A) → ∥ Tri (a < b) (a ≡ b) (b < a) ∥♯[ ℓ ])
        × ((a : A) → a < a → ⊥₀)
        × ((a b c : A) → a < b → b < c → a < c)
        × Sheafified.WellFounded♯ _<_ ℓ

  isPropIsSWO : isProp IsSWO
  isPropIsSWO = isProp× (isPropΠ λ _ → isPropΠ λ _ → squash♯′)
    (isProp× (isPropΠ λ _ → isPropΠ λ _ → isProp⊥)
      (isProp× (isPropΠ λ a → isPropΠ λ _ → isPropΠ λ c → isPropΠ λ _ → isPropΠ λ _ → R a c .fst .snd)
        (isPropΠ λ _ → Sheafified.isPropAcc♯ _<_ ℓ)))
    where
    squash♯′ : ∀ {ℓx} {X : Type ℓx} → isProp ∥ X ∥♯[ ℓ ]
    squash♯′ = ∥ _ ∥♯ₚ[ ℓ ] .snd

  nullIsSWO : isNull ℓ (IsSWO , isPropIsSWO)
  nullIsSWO P d f =
      (λ a b → isNull∥∥♯ _ P d λ p → f p .fst a b)
    , (λ a h → d λ p → f p .snd .fst a h)
    , (λ a b c h k → R a c .snd P d λ p → f p .snd .snd .fst a b c h k)
    , (λ a → Sheafified.isNullAcc♯ _<_ ℓ a P d λ p → f p .snd .snd .snd a)

  toSWO : IsSWO → SWO♯ A
  toSWO o = record
    { _<∙_   = _<_
    ; tri∙   = o .fst
    ; irr∙   = o .snd .fst
    ; trans∙ = o .snd .snd .fst
    ; wf∙    = o .snd .snd .snd }
```

</div>
</details>

```agda
OrderData : Type (ℓ-suc ℓ) → Type (ℓ-suc (ℓ-suc ℓ))
OrderData A = Σ[ R ∶ (A → A → Ω♯ ℓ) ] IsSWO R

order : {A : Type (ℓ-suc ℓ)} → OrderData A → SWO♯ A
order o = toSWO (o .fst) (o .snd)

isSetOrderData : {A : Type (ℓ-suc ℓ)} → isSet (OrderData A)
isSetOrderData = isSetΣ (isSetΠ2 λ _ _ → isSetHProp♯ ℓ (ℓ-suc ℓ)) (λ R → isProp→isSet (isPropIsSWO R))

isSheafOrderData : {A : Type (ℓ-suc ℓ)} → isSheaf ℓ (OrderData A)
isSheafOrderData = isSheafΣnull (isSheafΠ λ _ → isSheafΠ λ _ → isSheafHProp♯ {ℓ} {ℓ-suc ℓ})
  (λ R → IsSWO R , isPropIsSWO R) nullIsSWO
```

```agda
Mem : S → Type (ℓ-suc ℓ)
Mem A = Σ[ x ∶ S ] (x ∈ᵗ A)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓc : Level} {A : Type ℓc} (w : SWO♯ A) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open SWO♯ w using () renaming ( _<∙_ to _<ʷ_ )
  relOf : A → A → Type (ℓ-suc ℓ)
  relOf a b = a <ʷ b
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓb ℓc : Level} (B : Type ℓb) (C : Type ℓc) (w : SWO♯ C)
         (f : B → C) (finj : (u v : B) → f u ≡ f v → u ≡ v) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open SWO♯ w using () renaming
    ( _<∙_ to _<ᶜ_ ; tri∙ to triᶜ ; irr∙ to irrᶜ ; trans∙ to transᶜ ; wf∙ to wfᶜ )

  private
    _<ᵇ_ : B → B → Type (ℓ-suc ℓ)
    u <ᵇ v = f u <ᶜ f v

    module WB = Sheafified _<ᵇ_ ℓ

    pullAcc : (u : B) → WB.Acc♯ u
    pullAcc u = Sheafified.induction _<ᶜ_ ℓ wfᶜ Z nZ step (f u) u refl
      where
      Z : C → hProp _
      Z c = ((v : B) → f v ≡ c → WB.Acc♯ v) , isPropΠ λ _ → isPropΠ λ _ → WB.isPropAcc♯
      nZ : (c : C) → isNull ℓ (Z c)
      nZ c P d g v e = WB.isNullAcc♯ v P d λ p → g p v e
      step : (c : C) → ((c' : C) → c' <ᶜ c → ⟨ Z c' ⟩) → ⟨ Z c ⟩
      step c ih v e = WB.acc λ v' h → ih (f v') (subst (f v' <ᶜ_) e h) v' refl

  pullOrder : SWO♯ B
  pullOrder = record
    { _<∙_   = _<ᵇ_
    ; tri∙   = λ u v → map♯ (Tri-map (λ h → h) (finj u v) (λ h → h)) (triᶜ (f u) (f v))
    ; irr∙   = λ u h → irrᶜ (f u) h
    ; trans∙ = λ u v z → transᶜ (f u) (f v) (f z)
    ; wf∙    = pullAcc }
```

</div>
</details>

```agda
carry : (A : S) → SWO♯ (Mem A) → SWO♯ ⟪ A ⟫
carry A w = pullOrder ⟪ A ⟫ (Mem A) w toMem inj
  where
  toMem : ⟪ A ⟫ → Mem A
  toMem m = ⟪ A ⟫↪ m , member A m
  inj : (u v : ⟪ A ⟫) → toMem u ≡ toMem v → u ≡ v
  inj u v q = ↪-inj {v = A} (cong (λ p → p .fst) q)

New : S → Type (ℓ-suc ℓ)
New δ = Mem (Lset (sucV δ))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (δ : S) (w : SWO♯ ⟪ Lset δ ⟫) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private module NM = Naming (Lset δ) w

  denotesAt : S → NM.Name → Ω♯ ℓ
  denotesAt x = NM.Denotes x

  IsLeastName : NM.Name → S → Type (ℓ-suc ℓ)
  IsLeastName t x = IsLeast NM.nameOrder (denotesAt x) t

  leastNameOf : (a : New δ) → ∥ Σ[ t ∶ NM.Name ] IsLeastName t (a .fst) ∥♯[ ℓ ]
  leastNameOf a = NM.leastName (a .fst)
    (NM.names-complete (a .fst) (subst (a .fst ∈ᵗ_) (Lset-suc δ) (a .snd)))

  private
    uniq : ∀ {ℓg} (G : hProp ℓg) → isNull ℓ G → (x : S) (t t' : NM.Name)
         → IsLeastName t x → IsLeastName t' x → (t ≡ t' → ⟨ G ⟩) → ⟨ G ⟩
    uniq G nG x t t' h h' k = rec♯ G nG decide (NM.≺ₙ-tri t t')
      where
      decide : Tri (t NM.≺ₙ t') (t ≡ t') (t' NM.≺ₙ t) → ⟨ G ⟩
      decide (lt l) = ⊥₀-rec (h' .snd t (h .fst) l)
      decide (eq e) = k e
      decide (gt g) = ⊥₀-rec (h .snd t' (h' .fst) g)

    ByName : New δ → New δ → Type (ℓ-suc ℓ)
    ByName a b = Σ[ t₁ ∶ NM.Name ] Σ[ t₂ ∶ NM.Name ]
                   (IsLeastName t₁ (a .fst) × IsLeastName t₂ (b .fst) × (t₁ NM.≺ₙ t₂))

    R : New δ → New δ → Ω♯ ℓ
    R a b = ∥ ByName a b ∥♯ₚ[ ℓ ] , isNull∥∥♯ _

    sameNew : (a b : New δ) (t₁ t₂ : NM.Name) → IsLeastName t₁ (a .fst) → IsLeastName t₂ (b .fst)
            → t₁ ≡ t₂ → a ≡ b
    sameNew a b t₁ t₂ h₁ h₂ e = Σ≡Prop (λ x → (x ∈ Lset (sucV δ)) .fst .snd)
      (sym (h₁ .fst) ∙ cong NM.denote e ∙ h₂ .fst)

    tri : (a b : New δ) → ∥ Tri ⟨ R a b ⟩♯ (a ≡ b) ⟨ R b a ⟩♯ ∥♯[ ℓ ]
    tri a b = bind♯ (leastNameOf a) λ s → bind♯ (leastNameOf b) λ u →
      map♯ (pick s u) (NM.≺ₙ-tri (s .fst) (u .fst))
      where
      pick : (s : Σ[ t ∶ NM.Name ] IsLeastName t (a .fst)) (u : Σ[ t ∶ NM.Name ] IsLeastName t (b .fst))
           → Tri (s .fst NM.≺ₙ u .fst) (s .fst ≡ u .fst) (u .fst NM.≺ₙ s .fst)
           → Tri ⟨ R a b ⟩♯ (a ≡ b) ⟨ R b a ⟩♯
      pick s u (lt l) = lt ∣ s .fst , u .fst , s .snd , u .snd , l ∣♯
      pick s u (eq e) = eq (sameNew a b (s .fst) (u .fst) (s .snd) (u .snd) e)
      pick s u (gt g) = gt ∣ u .fst , s .fst , u .snd , s .snd , g ∣♯

    irr : (a : New δ) → ⟨ R a a ⟩♯ → ⊥₀
    irr a h = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ)
      (λ t → uniq (⊥ {ℓ-zero}) (null⊥ ℓ) (a .fst) (t .fst) (t .snd .fst) (t .snd .snd .fst) (t .snd .snd .snd .fst)
               λ e → lift (NM.≺ₙ-irr (t .fst) (subst (t .fst NM.≺ₙ_) (sym e) (t .snd .snd .snd .snd))))
      h .lower

    trans : (a b c : New δ) → ⟨ R a b ⟩♯ → ⟨ R b c ⟩♯ → ⟨ R a c ⟩♯
    trans a b c h k = rec♯ (R a c .fst) (R a c .snd) (λ s → rec♯ (R a c .fst) (R a c .snd) (join s) k) h
      where
      join : ByName a b → ByName b c → ⟨ R a c ⟩♯
      join (t₁ , t₂ , h₁ , h₂ , l) (t₂' , t₃ , h₂' , h₃ , l') =
        uniq (R a c .fst) (R a c .snd) (b .fst) t₂ t₂' h₂ h₂'
          λ e → ∣ t₁ , t₃ , h₁ , h₃ , NM.≺ₙ-trans t₁ t₂ t₃ l (subst (NM._≺ₙ t₃) (sym e) l') ∣♯

    module WR = Sheafified (λ a b → ⟨ R a b ⟩♯) ℓ

    wf : WR.WellFounded♯
    wf a = rec♯ (WR.Acc♯ a , WR.isPropAcc♯) (WR.isNullAcc♯ a)
      (λ s → Sheafified.induction NM._≺ₙ_ ℓ NM.≺ₙ-wf Z nZ step (s .fst) a (s .snd)) (leastNameOf a)
      where
      Z : NM.Name → hProp (ℓ-suc ℓ)
      Z t = ((c : New δ) → IsLeastName t (c .fst) → WR.Acc♯ c)
          , isPropΠ λ _ → isPropΠ λ _ → WR.isPropAcc♯
      nZ : (t : NM.Name) → isNull ℓ (Z t)
      nZ t P d f c h = WR.isNullAcc♯ c P d λ p → f p c h
      step : (t : NM.Name) → ((t' : NM.Name) → t' NM.≺ₙ t → ⟨ Z t' ⟩) → ⟨ Z t ⟩
      step t ih c hc = WR.acc λ b r → rec♯ (WR.Acc♯ b , WR.isPropAcc♯) (WR.isNullAcc♯ b)
        (λ u → uniq (WR.Acc♯ b , WR.isPropAcc♯) (WR.isNullAcc♯ b) (c .fst) (u .snd .fst) t (u .snd .snd .snd .fst) hc
                 λ e → ih (u .fst) (subst (u .fst NM.≺ₙ_) e (u .snd .snd .snd .snd)) b (u .snd .snd .fst))
        r

  opaque
    stepAt : OrderData (New δ)
    stepAt = R , (tri , irr , trans , wf)

  opaque
    unfolding stepAt
    stepAt-fill : (a b : New δ) (t₁ t₂ : NM.Name)
                → IsLeastName t₁ (a .fst) → IsLeastName t₂ (b .fst)
                → t₁ NM.≺ₙ t₂ → ⟨ stepAt .fst a b ⟩♯
    stepAt-fill a b t₁ t₂ h₁ h₂ l = ∣ t₁ , t₂ , h₁ , h₂ , l ∣♯

    stepAt-read : (a b : New δ) (t₁ t₂ : NM.Name)
                → IsLeastName t₁ (a .fst) → IsLeastName t₂ (b .fst)
                → ⟨ stepAt .fst a b ⟩♯ → ∥ t₁ NM.≺ₙ t₂ ∥♯[ ℓ ]
    stepAt-read a b t₁ t₂ h₁ h₂ = rec♯ ∥ t₁ NM.≺ₙ t₂ ∥♯ₚ[ ℓ ] (isNull∥∥♯ _) λ u →
      uniq ∥ t₁ NM.≺ₙ t₂ ∥♯ₚ[ ℓ ] (isNull∥∥♯ _) (a .fst) (u .fst) t₁ (u .snd .snd .fst) h₁ λ e₁ →
      uniq ∥ t₁ NM.≺ₙ t₂ ∥♯ₚ[ ℓ ] (isNull∥∥♯ _) (b .fst) (u .snd .fst) t₂ (u .snd .snd .snd .fst) h₂ λ e₂ →
      ∣ subst2 NM._≺ₙ_ e₁ e₂ (u .snd .snd .snd .snd) ∣♯
```

</div>
</details>

```agda
Under : (δ : S) → OrderData (New δ) → S → S → Type (ℓ-suc ℓ)
Under δ v x y = Σ[ hx ∶ x ∈ᵗ Lset (sucV δ) ] Σ[ hy ∶ y ∈ᵗ Lset (sucV δ) ] ⟨ v .fst (x , hx) (y , hy) ⟩♯

under-at : (δ : S) (v : OrderData (New δ)) (x y : S)
           (hx : x ∈ᵗ Lset (sucV δ)) (hy : y ∈ᵗ Lset (sucV δ))
         → Under δ v x y → ⟨ v .fst (x , hx) (y , hy) ⟩♯
under-at δ v x y hx hy u =
  subst2 (λ p q → ⟨ v .fst (x , p) (y , q) ⟩♯)
    ((x ∈ Lset (sucV δ)) .fst .snd (u .fst) hx) ((y ∈ Lset (sucV δ)) .fst .snd (u .snd .fst) hy)
    (u .snd .snd)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Family (γ : S)
              (IH : (δ : S) → δ ∈ᵗ γ → IsOrd δ → OrderData (Mem (Lset δ)))
              (ordγ : IsOrd γ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Member : Type (ℓ-suc ℓ)
    Member = Mem (Lset γ)

    memberL : (a : Member) → ⟨ isL (a .fst) ⟩
    memberL a = Lset→isL γ ordγ (a .fst) (a .snd)

    newIn : (a : Member) → a .fst ∈ᵗ Lset (sucV (birth (a .fst) (memberL a)))
    newIn a = birth-mem (a .fst) (memberL a)

  bornAt : Member → Mem γ
  bornAt a = birth (a .fst) (memberL a) , birth-in γ ordγ (a .fst) (memberL a) (a .snd)

  stepIn : (d : Mem γ) → OrderData (New (d .fst))
  stepIn d = stepAt (d .fst) (carry (Lset (d .fst))
    (order (IH (d .fst) (d .snd) (mem-ord {A = γ} ordγ (d .fst) (d .snd)))))

  UnderAt : (d : Mem γ) → Member → Member → Type (ℓ-suc ℓ)
  UnderAt d a b = Under (d .fst) (stepIn d) (a .fst) (b .fst)

  Before : Member → Member → Type (ℓ-suc ℓ)
  Before a b = (bornAt a .fst ∈ᵗ bornAt b .fst) ⊎ ((bornAt b .fst ≡ bornAt a .fst) × UnderAt (bornAt a) a b)

  famRel : Member → Member → Ω♯ ℓ
  famRel a b = ∥ Before a b ∥♯ₚ[ ℓ ] , isNull∥∥♯ _

  private
    _≺_ : Member → Member → Type (ℓ-suc ℓ)
    a ≺ b = ⟨ famRel a b ⟩♯

    packBirth : (d z : Mem γ) → d .fst ≡ z .fst → d ≡ z
    packBirth d z = Σ≡Prop (λ v → (v ∈ γ) .fst .snd)

    stepTrans : (d : Mem γ) → _
    stepTrans d = stepIn d .snd .snd .snd .fst

    ≺-irr : (a : Member) → a ≺ a → ⊥₀
    ≺-irr a h = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ b → lift (go b)) h .lower
      where
      go : Before a a → ⊥₀
      go (inl h) = ∈-irrefl (bornAt a .fst) h
      go (inr (_ , u)) = stepIn (bornAt a) .snd .snd .fst (a .fst , newIn a)
        (under-at (bornAt a .fst) (stepIn (bornAt a)) (a .fst) (a .fst) (newIn a) (newIn a) u)

    ≺-trans : (a b c : Member) → a ≺ b → b ≺ c → a ≺ c
    ≺-trans a b c h k = rec♯ (famRel a c .fst) (famRel a c .snd)
      (λ s → rec♯ (famRel a c .fst) (famRel a c .snd) (λ t → ∣ go s t ∣♯) k) h
      where
      go : Before a b → Before b c → Before a c
      go (inl h) (inl k) = inl (birth-ord (c .fst) (memberL c) .fst h k)
      go (inl h) (inr (e , _)) = inl (subst (bornAt a .fst ∈ᵗ_) (sym e) h)
      go (inr (e , _)) (inl k) = inl (subst (_∈ᵗ bornAt c .fst) e k)
      go (inr (e , u)) (inr (eb , v)) = inr (eb ∙ e , joined)
        where
        d : Mem γ
        d = bornAt a
        moved : UnderAt d b c
        moved = subst (λ z → UnderAt z b c) (packBirth (bornAt b) d e) v
        joined : UnderAt d a c
        joined = u .fst , (moved .snd .fst
          , stepTrans d (a .fst , u .fst) (b .fst , moved .fst) (c .fst , moved .snd .fst)
              (under-at (d .fst) (stepIn d) (a .fst) (b .fst) (u .fst) (moved .fst) u)
              (under-at (d .fst) (stepIn d) (b .fst) (c .fst) (moved .fst) (moved .snd .fst) moved))

    ≺-tri : (a b : Member) → ∥ Tri (a ≺ b) (a ≡ b) (b ≺ a) ∥♯[ ℓ ]
    ≺-tri a b = bind♯ (ord-tri (bornAt a .fst) (birth-ord (a .fst) (memberL a))
                               (bornAt b .fst) (birth-ord (b .fst) (memberL b))) byBirth
      where
      T : Type (ℓ-suc ℓ)
      T = Tri (a ≺ b) (a ≡ b) (b ≺ a)
      byBirth : Tri₃ (bornAt a .fst) (bornAt b .fst) → ∥ T ∥♯[ ℓ ]
      byBirth (inl h)       = ∣ lt ∣ inl h ∣♯ ∣♯
      byBirth (inr (inr h)) = ∣ gt ∣ inl h ∣♯ ∣♯
      byBirth (inr (inl e)) = map♯ bySteps (stepIn (bornAt a) .snd .fst (a .fst , ha) (b .fst , hb))
        where
        ha : a .fst ∈ᵗ Lset (sucV (bornAt a .fst))
        ha = newIn a
        hb : b .fst ∈ᵗ Lset (sucV (bornAt a .fst))
        hb = subst (λ v → b .fst ∈ᵗ Lset (sucV v)) (sym e) (newIn b)
        bySteps : Tri ⟨ stepIn (bornAt a) .fst (a .fst , ha) (b .fst , hb) ⟩♯
                      ((a .fst , ha) ≡ (b .fst , hb))
                      ⟨ stepIn (bornAt a) .fst (b .fst , hb) (a .fst , ha) ⟩♯
                → T
        bySteps (lt h) = lt ∣ inr (sym e , (ha , hb , h)) ∣♯
        bySteps (eq q) = eq (Σ≡Prop (λ v → (v ∈ Lset γ) .fst .snd) (cong (λ p → p .fst) q))
        bySteps (gt h) = gt ∣ inr (e , subst (λ z → UnderAt z b a) (packBirth (bornAt a) (bornAt b) e) (hb , ha , h)) ∣♯

    module WF = Sheafified _≺_ ℓ

    accByBirth : (δ : S) (i : δ ∈ᵗ γ) (b : Member) → bornAt b ≡ (δ , i) → WF.Acc♯ b
    accByBirth = ∈-induction Motive nMotive outer
      where
      Motive : S → hProp (ℓ-suc ℓ)
      Motive δ = ((i : δ ∈ᵗ γ) (b : Member) → bornAt b ≡ (δ , i) → WF.Acc♯ b)
               , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → WF.isPropAcc♯
      nMotive : (δ : S) → isNull ℓ (Motive δ)
      nMotive δ P d f i b q = WF.isNullAcc♯ b P d λ p → f p i b q
      outer : (δ : S) → ((z : S) → z ∈ᵗ δ → ⟨ Motive z ⟩) → ⟨ Motive δ ⟩
      outer δ ih i b q = inside (b .fst , hb) b q refl
        where
        d : Mem γ
        d = δ , i
        hb : b .fst ∈ᵗ Lset (sucV δ)
        hb = subst (λ z → b .fst ∈ᵗ Lset (sucV (z .fst))) q (newIn b)
        module WS = Sheafified (λ u v → ⟨ stepIn d .fst u v ⟩♯) ℓ
        Z : New δ → hProp (ℓ-suc ℓ)
        Z u = ((c : Member) → bornAt c ≡ d → c .fst ≡ u .fst → WF.Acc♯ c)
            , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → WF.isPropAcc♯
        nZ : (u : New δ) → isNull ℓ (Z u)
        nZ u P dn f c qc e = WF.isNullAcc♯ c P dn λ p → f p c qc e
        step : (u : New δ) → ((v : New δ) → ⟨ stepIn d .fst v u ⟩♯ → ⟨ Z v ⟩) → ⟨ Z u ⟩
        step u ihu c qc eu = WF.acc λ c' r → rec♯ (WF.Acc♯ c' , WF.isPropAcc♯) (WF.isNullAcc♯ c') (go c') r
          where
          go : (c' : Member) → Before c' c → WF.Acc♯ c'
          go c' (inl h) = ih (bornAt c' .fst) (subst (λ v → bornAt c' .fst ∈ᵗ v) (cong (λ p → p .fst) qc) h)
                            (bornAt c' .snd) c' refl
          go c' (inr (eb , v)) = ihu (c' .fst , hc) below c' qc' refl
            where
            qc' : bornAt c' ≡ d
            qc' = packBirth (bornAt c') d (sym eb ∙ cong (λ p → p .fst) qc)
            moved : UnderAt d c' c
            moved = subst (λ z → UnderAt z c' c) qc' v
            hc : c' .fst ∈ᵗ Lset (sucV δ)
            hc = moved .fst
            below : ⟨ stepIn d .fst (c' .fst , hc) u ⟩♯
            below = subst (λ z → ⟨ stepIn d .fst (c' .fst , hc) z ⟩♯)
              (Σ≡Prop (λ x → (x ∈ Lset (sucV δ)) .fst .snd) eu)
              (under-at δ (stepIn d) (c' .fst) (c .fst) hc (moved .snd .fst) moved)
        inside : (u : New δ) → ⟨ Z u ⟩
        inside = Sheafified.induction (λ u v → ⟨ stepIn d .fst u v ⟩♯) ℓ (stepIn d .snd .snd .snd .snd) Z nZ step

    ≺-wf : WF.WellFounded♯
    ≺-wf a = accByBirth (bornAt a .fst) (bornAt a .snd) a refl

  famOrder : OrderData (Mem (Lset γ))
  famOrder = famRel , (≺-tri , ≺-irr , ≺-trans , ≺-wf)
```

</div>
</details>

```agda
opaque
  famStep : (γ : S) → ((δ : S) → δ ∈ᵗ γ → IsOrd δ → OrderData (Mem (Lset δ)))
          → IsOrd γ → OrderData (Mem (Lset γ))
  famStep = Family.famOrder

  famStep-rel : (γ : S) (rec : (δ : S) → δ ∈ᵗ γ → IsOrd δ → OrderData (Mem (Lset δ))) (oγ : IsOrd γ)
              → famStep γ rec oγ .fst ≡ Family.famRel γ rec oγ
  famStep-rel γ rec oγ = refl
```

`-- perf:` `famStep` is sealed with its read lemma `famStep-rel`, and `Y` is passed explicitly: otherwise comparing the two sides of `orderData-step` unfolds the whole family order (3.7 s).

```agda
private
  Y : S → Type (ℓ-suc (ℓ-suc ℓ))
  Y γ = IsOrd γ → OrderData (Mem (Lset γ))

  setY : (γ : S) → isSet (Y γ)
  setY γ = isSetΠ λ _ → isSetOrderData

  sheafY : (γ : S) → isSheaf ℓ (Y γ)
  sheafY γ = isSheafΠ λ _ → isSheafOrderData

opaque
  orderData : (γ : S) → IsOrd γ → OrderData (Mem (Lset γ))
  orderData = ∈-rec {Y = Y} setY sheafY famStep

opaque
  unfolding orderData
  orderData-step : (γ : S) → orderData γ ≡ famStep γ (λ δ _ → orderData δ)
  orderData-step = ∈-rec-eq {Y = Y} setY sheafY famStep

orderAt : (γ : S) → IsOrd γ → SWO♯ (Mem (Lset γ))
orderAt γ oγ = order (orderData γ oγ)

stageOrder : (γ : S) → IsOrd γ → SWO♯ ⟪ Lset γ ⟫
stageOrder γ oγ = carry (Lset γ) (orderAt γ oγ)
```
