```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The cumulative hierarchy
<!--zh-->
# 累积层级
<!--ja-->
# 累積階層
<!--/-->

```agda
open import Base.Prelude
```

<!--en-->
This chapter defines the cumulative hierarchy as the higher inductive type `V♯`{.Agda}, which is closed under gluing along dense propositions and is therefore a sheaf, with a membership relation `_∈_`{.Agda} valued in null propositions. It equips the hierarchy with the structure `𝒮ᵥ`{.Agda} and proves extensionality, the well-foundedness of membership (`foundationV`{.Agda}), and recursion and induction along membership. The chapter is parameterized by a universe level `ℓ`{.Agda}.
<!--zh-->
本章把累积层级定义为高阶归纳类型 `V♯`{.Agda}。它在沿稠密命题的粘合下封闭，因而是一个层，其成员关系 `_∈_`{.Agda} 取值于零化命题。本章为层级配备结构 `𝒮ᵥ`{.Agda}，并证明外延性、成员关系的良基性 `foundationV`{.Agda}，以及沿成员关系的递归与归纳。本章以宇宙层级 `ℓ`{.Agda} 为参数。
<!--ja-->
本章は累積階層を高階帰納型 `V♯`{.Agda} として定義する。この型は稠密命題に沿った貼り合わせで閉じており、したがって層であり、帰属関係 `_∈_`{.Agda} は零化命題に値をとる。階層に構造 `𝒮ᵥ`{.Agda} を備え、外延性、帰属関係の整礎性 `foundationV`{.Agda}、帰属関係に沿った再帰と帰納を示す。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。
<!--/-->

```agda
module V.Hierarchy {ℓ : Level} where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isDense; isNull; isSheaf; nullΠ; Ω♯; ⟨_⟩♯; hProp♯≡; isSetHProp♯
        ; glueHProp♯; glueHProp♯-β; sepHProp♯
        ; ∥_∥♯[_]; ∣_∣♯; ∥_∥♯ₚ[_]; null∥∥♯; rec♯; recΩ; bind♯ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
```

```agda
open import Cubical.Foundations.Equiv using ( fiber )
open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
```

```agda
data V♯ : Type (ℓ-suc ℓ) where
  sett   : (X : Type ℓ) → (X → V♯) → V♯
  seteq  : (X Y : Type ℓ) (ix : X → V♯) (iy : Y → V♯)
         → ((a : X) → ∥ fiber iy (ix a) ∥♯[ ℓ ])
         → ((b : Y) → ∥ fiber ix (iy b) ∥♯[ ℓ ])
         → sett X ix ≡ sett Y iy
  glue   : (P : hProp ℓ) → isDense P → (⟨ P ⟩ → V♯) → V♯
  glue-β : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯) (p : ⟨ P ⟩) → glue P d h ≡ h p
  sep    : (P : hProp ℓ) → isDense P → (x y : V♯) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  trunc  : isSet V♯
```

```agda
private
  transfer : {X Y : Type ℓ} {ix : X → V♯} {iy : Y → V♯} {A : V♯}
           → ((a : X) → ∥ fiber iy (ix a) ∥♯[ ℓ ]) → ∥ fiber ix A ∥♯[ ℓ ] → ∥ fiber iy A ∥♯[ ℓ ]
  transfer f t = bind♯ t λ u → bind♯ (f (u .fst)) λ v → ∣ v .fst , v .snd ∙ u .snd ∣♯

infix 5 _∈_
_∈_ : V♯ → V♯ → Ω♯ ℓ
A ∈ sett X ix = ∥ fiber ix A ∥♯ₚ[ ℓ ] , null∥∥♯ (fiber ix A)
A ∈ seteq X Y ix iy f g i =
  hProp♯≡ {A = A ∈ sett X ix} {B = A ∈ sett Y iy} (transfer f) (transfer g) i
A ∈ glue P d h = glueHProp♯ P d (λ p → A ∈ h p)
A ∈ glue-β P d h p i = glueHProp♯-β P d (λ p → A ∈ h p) p i
A ∈ sep P d x y k i = sepHProp♯ P d (A ∈ x) (A ∈ y) (λ p j → A ∈ k p j) i
A ∈ trunc x y p q i j =
  isSetHProp♯ ℓ (ℓ-suc ℓ) (A ∈ x) (A ∈ y) (λ k → A ∈ p k) (λ k → A ∈ q k) i j
```

```agda
Path♯ : V♯ → V♯ → hProp (ℓ-suc ℓ)
Path♯ x y = (x ≡ y) , trunc x y

nullPath : (x y : V♯) → isNull ℓ (Path♯ x y)
nullPath x y P d f = sep P d x y f

PathΩ : V♯ → V♯ → Ω♯ ℓ
PathΩ x y = Path♯ x y , nullPath x y

recPath : ∀ {ℓx} {X : Type ℓx} (u v : V♯) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
recPath u v f t = recΩ (PathΩ u v) f t
```

```agda
𝒮ᵥ : ZFStructure (ℓ-suc ℓ) (Ω♯ ℓ)
𝒮ᵥ = record
  { S      = V♯
  ; isSetS = trunc
  ; _≈ˢ_   = λ x y → ((x ≡ y) , trunc x y) , λ P d f → sep P d x y f
  ; _∈ˢ_   = _∈_ }

open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
elimProp : ∀ {ℓz} {Z : V♯ → Type ℓz} → ((s : V♯) → isProp (Z s))
         → ((X : Type ℓ) (ix : X → V♯) → ((x : X) → Z (ix x)) → Z (sett X ix))
         → ((P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
            → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h))
         → (s : V♯) → Z s
elimProp pZ st gl (sett X ix) = st X ix (λ x → elimProp pZ st gl (ix x))
elimProp pZ st gl (seteq X Y ix iy f g i) =
  isProp→PathP (λ i → pZ (seteq X Y ix iy f g i))
    (st X ix (λ x → elimProp pZ st gl (ix x)))
    (st Y iy (λ y → elimProp pZ st gl (iy y))) i
elimProp pZ st gl (glue P d h) = gl P d h (λ p → elimProp pZ st gl (h p))
elimProp pZ st gl (glue-β P d h p i) =
  isProp→PathP (λ i → pZ (glue-β P d h p i))
    (gl P d h (λ p → elimProp pZ st gl (h p))) (elimProp pZ st gl (h p)) i
elimProp pZ st gl (sep P d x y k i) =
  isProp→PathP (λ i → pZ (sep P d x y k i)) (elimProp pZ st gl x) (elimProp pZ st gl y) i
elimProp pZ st gl (trunc x y p q i j) =
  isProp→SquareP (λ i j → pZ (trunc x y p q i j))
    (λ _ → elimProp pZ st gl x) (λ _ → elimProp pZ st gl y)
    (cong (elimProp pZ st gl) p) (cong (elimProp pZ st gl) q) i j
```

```agda
elimNull : ∀ {ℓz} (Z : V♯ → hProp ℓz) → ((s : V♯) → isNull ℓ (Z s))
         → ((X : Type ℓ) (ix : X → V♯) → ((x : X) → ⟨ Z (ix x) ⟩) → ⟨ Z (sett X ix) ⟩)
         → (s : V♯) → ⟨ Z s ⟩
elimNull Z n st = elimProp (λ s → ⟨ Z s ⟩isProp) st glueCase
  where
  glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) → ⟨ Z (h p) ⟩) → ⟨ Z (glue P d h) ⟩
  glueCase P d h r = n (glue P d h) P d λ p → subst (λ s → ⟨ Z s ⟩) (sym (glue-β P d h p)) (r p)
```

```agda
isSheafV♯ : isSheaf ℓ V♯
isSheafV♯ P d = isoToEquiv (iso (λ x _ → x) (glue P d)
  (λ h → funExt λ p → glue-β P d h p)
  (λ x → sep P d (glue P d (λ _ → x)) x (glue-β P d (λ _ → x)))) .snd
```

```agda
private
  Ext : V♯ → V♯ → hProp (ℓ-suc ℓ)
  Ext x y = (((z : V♯) → z ∈ᵗ x → z ∈ᵗ y) → ((z : V♯) → z ∈ᵗ y → z ∈ᵗ x) → x ≡ y)
          , isPropΠ2 λ _ _ → trunc x y

  nullExt : (x y : V♯) → isNull ℓ (Ext x y)
  nullExt x y P d f s t = sep P d x y λ p → f p s t

extensionality : (x y : V♯)
               → ((z : V♯) → z ∈ᵗ x → z ∈ᵗ y) → ((z : V♯) → z ∈ᵗ y → z ∈ᵗ x) → x ≡ y
extensionality = elimNull (λ x → ∀[ y ∶ V♯ ] Ext x y) (λ x → nullΠ ℓ (Ext x) (nullExt x)) settCase
  where
  settCase : (X : Type ℓ) (ix : X → V♯) → ((x : X) → ⟨ ∀[ y ∶ V♯ ] Ext (ix x) y ⟩)
           → ⟨ ∀[ y ∶ V♯ ] Ext (sett X ix) y ⟩
  settCase X ix _ = elimNull (Ext (sett X ix)) (nullExt (sett X ix)) λ Y iy _ s t →
    seteq X Y ix iy (λ a → s (ix a) ∣ a , refl ∣♯) (λ b → t (iy b) ∣ b , refl ∣♯)

extensionalV : {a b : V♯} → ((x : V♯) → (x ∈ a) ≡ (x ∈ b)) → a ≡ b
extensionalV {a} {b} h =
  extensionality a b (λ z → subst ⟨_⟩♯ (h z)) (λ z → subst ⟨_⟩♯ (sym (h z)))
```

```agda
private module W = Sheafified _∈ᵗ_ ℓ

foundationV : W.WellFounded♯
foundationV = elimProp (λ x → W.isPropAcc♯) settCase glueCase
  where
  settCase : (X : Type ℓ) (ix : X → V♯) → ((a : X) → W.Acc♯ (ix a)) → W.Acc♯ (sett X ix)
  settCase X ix ih = W.acc λ y m →
    rec♯ (W.Acc♯ y , W.isPropAcc♯) (W.nullAcc♯ y) (λ u → subst W.Acc♯ (u .snd) (ih (u .fst))) m
  glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) → W.Acc♯ (h p)) → W.Acc♯ (glue P d h)
  glueCase P d h ih = W.acc λ y m → W.glue P d (λ p → W.access (ih p) y (m p))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓy} {Y : V♯ → Type ℓy} (setY : (x : V♯) → isSet (Y x))
         (sY : (x : V♯) → isSheaf ℓ (Y x))
         (step : (x : V♯) → ((y : V♯) → y ∈ᵗ x → Y y) → Y x) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private module R = W.Rec setY sY step

  ∈-rec : (x : V♯) → Y x
  ∈-rec x = R.rec (foundationV x)

  ∈-rec-eq : (x : V♯) → ∈-rec x ≡ step x (λ y _ → ∈-rec y)
  ∈-rec-eq x = W.RecLaw.rec-eq setY sY step (foundationV x)
    ∙ cong (step x) (funExt λ y → funExt λ r →
        cong (R.rec {y}) (W.isPropAcc♯ (W.access (foundationV x) y r) (foundationV y)))
```

</div>
</details>

```agda
∈-induction : ∀ {ℓz} (Z : V♯ → hProp ℓz) → ((x : V♯) → isNull ℓ (Z x))
            → ((x : V♯) → ((y : V♯) → y ∈ᵗ x → ⟨ Z y ⟩) → ⟨ Z x ⟩) → (x : V♯) → ⟨ Z x ⟩
∈-induction = W.induction foundationV

∈-irrefl : (A : V♯) → A ∈ᵗ A → ⊥₀
∈-irrefl = ∈-induction Irr (λ x P d f m → d λ p → f p m) λ x ih m → ih x m m
  where
  Irr : V♯ → hProp (ℓ-suc ℓ)
  Irr x = (x ∈ᵗ x → ⊥₀) , isPropΠ λ _ → isProp⊥
```
