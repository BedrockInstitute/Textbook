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
This chapter defines the cumulative hierarchy as the higher inductive type `V♯`{.Agda}, which is closed under gluing along dense propositions and is therefore a sheaf, with a membership relation `_∈_`{.Agda} valued in null propositions. It equips the hierarchy with the structure `𝒮ᵥ`{.Agda} and proves extensionality, the well-foundedness of membership (`foundationV`{.Agda}), and recursion and induction along membership. With no assumption, the hierarchy is locally small: the bisimulation `_~_`{.Agda} gives every equality and every membership a small truth value (`locallySmall`{.Agda}, `∈-small`{.Agda}). Every set is merely presented as a `sett`{.Agda} (`presented`{.Agda}), and a set can be separated by any condition valued in the small truth values (`separate₀`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda}.
<!--zh-->
本章把累积层级定义为高阶归纳类型 `V♯`{.Agda}。它在沿稠密命题的粘合下封闭，因而是一个层，其成员关系 `_∈_`{.Agda} 取值于零化命题。本章为层级配备结构 `𝒮ᵥ`{.Agda}，并证明外延性、成员关系的良基性 `foundationV`{.Agda}，以及沿成员关系的递归与归纳。无需任何假设，层级是局部小的：互模拟 `_~_`{.Agda} 为每个等式与每个成员关系提供小真值 (`locallySmall`{.Agda}、`∈-small`{.Agda})。每个集合都单纯地呈现为一个 `sett`{.Agda} (`presented`{.Agda})，并且集合可以按任何取值于小真值的条件分离 (`separate₀`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 为参数。
<!--ja-->
本章は累積階層を高階帰納型 `V♯`{.Agda} として定義する。この型は稠密命題に沿った貼り合わせで閉じており、したがって層であり、帰属関係 `_∈_`{.Agda} は零化命題に値をとる。階層に構造 `𝒮ᵥ`{.Agda} を備え、外延性、帰属関係の整礎性 `foundationV`{.Agda}、帰属関係に沿った再帰と帰納を示す。仮定なしに階層は局所的に小さい。双模倣 `_~_`{.Agda} がすべての等式とすべての帰属関係に小さな真理値を与える (`locallySmall`{.Agda}、`∈-small`{.Agda})。すべての集合は単に `sett`{.Agda} として提示され (`presented`{.Agda})、集合は小さな真理値に値をとる任意の条件で分出できる (`separate₀`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。
<!--/-->

```agda
module V.Hierarchy {ℓ : Level} where
```

```agda
open import Base.Impredicativity using ( hasSize )
open import Base.DoubleNegationSheaf
  using ( isDense; isNull; isSheaf; nullΠ; null∧; null¬; Ω♯; ⟨_⟩♯; hProp♯≡; isSetHProp♯
        ; glueHProp♯; glueHProp♯-β; sepHProp♯; Ω₀; Ω₀≡
        ; ∥_∥♯[_]; ∣_∣♯; ∥_∥♯ₚ[_]; squash♯; dense♯; null∥∥♯; rec♯; recΩ; bind♯; map♯ )
open import Base.InternalClassical using ( isPropHasSize )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
```

```agda
open import Cubical.Foundations.Equiv using ( fiber; propBiimpl→Equiv; equivΠCod )
open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
open import Cubical.Foundations.HLevels using ( isPropΠ3 )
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

```agda
Mem : V♯ → Type (ℓ-suc ℓ)
Mem v = Σ[ z ∶ V♯ ] z ∈ᵗ v
```

```agda
private
  ⊥ₚ : hProp ℓ-zero
  ⊥ₚ = ⊥₀ , isProp⊥

  null⊥₀ : isNull ℓ ⊥ₚ
  null⊥₀ P d h = d h

  isProp∈ : (z v : V♯) → isProp (z ∈ᵗ v)
  isProp∈ z v = (z ∈ v) .fst .snd

  glue₀ : (P : hProp ℓ) → isDense P → (⟨ P ⟩ → Ω₀ ℓ) → Ω₀ ℓ
  glue₀ = glueHProp♯ {ℓ} {ℓ}

  glue₀-β : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → Ω₀ ℓ) (p : ⟨ P ⟩) → glue₀ P d h ≡ h p
  glue₀-β = glueHProp♯-β {ℓ} {ℓ}

  sep₀ : (P : hProp ℓ) → isDense P → (A B : Ω₀ ℓ) → (⟨ P ⟩ → A ≡ B) → A ≡ B
  sep₀ = sepHProp♯ {ℓ} {ℓ}

  nn : Type ℓ → Ω₀ ℓ
  nn A = ¬ NA , null¬ ℓ NA
    where
    NA : hProp ℓ
    NA = (A → ⊥₀) , isPropΠ λ _ → isProp⊥

  _∧₀_ : Ω₀ ℓ → Ω₀ ℓ → Ω₀ ℓ
  A ∧₀ B = (A .fst ∧ B .fst) , null∧ ℓ (A .fst) (B .fst) (A .snd) (B .snd)

  ∀₀ : {X : Type ℓ} → (X → Ω₀ ℓ) → Ω₀ ℓ
  ∀₀ {X} F = (∀[ x ∶ X ] F x .fst) , nullΠ ℓ (λ x → F x .fst) (λ x → F x .snd)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module Inner (X : Type ℓ) (r : X → V♯ → Ω₀ ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Rel : (Y : Type ℓ) (iy : Y → V♯) → Ω₀ ℓ
  Rel Y iy = (∀₀ λ x → nn (Σ[ y ∶ Y ] ⟨ r x (iy y) ⟩♯))
           ∧₀ (∀₀ λ y → nn (Σ[ x ∶ X ] ⟨ r x (iy y) ⟩♯))

  transferRel : {Y Y' : Type ℓ} {iy : Y → V♯} {iy' : Y' → V♯}
           → ((y : Y) → ∥ fiber iy' (iy y) ∥♯[ ℓ ])
           → ((y' : Y') → ∥ fiber iy (iy' y') ∥♯[ ℓ ])
           → ⟨ Rel Y iy ⟩♯ → ⟨ Rel Y' iy' ⟩♯
  transferRel {Y} {Y'} {iy} {iy'} f g (a , b) = a' , b'
    where
    a' : (x : X) → ((Σ[ y' ∶ Y' ] ⟨ r x (iy' y') ⟩♯) → ⊥₀) → ⊥₀
    a' x k = a x λ u → rec♯ ⊥ₚ null⊥₀
      (λ v → k (v .fst , subst (λ w → ⟨ r x w ⟩♯) (sym (v .snd)) (u .snd))) (f (u .fst))
    b' : (y' : Y') → ((Σ[ x ∶ X ] ⟨ r x (iy' y') ⟩♯) → ⊥₀) → ⊥₀
    b' y' k = rec♯ ⊥ₚ null⊥₀
      (λ v → b (v .fst) λ u → k (u .fst , subst (λ w → ⟨ r (u .fst) w ⟩♯) (v .snd) (u .snd))) (g y')

  inner : V♯ → Ω₀ ℓ
  inner (sett Y iy) = Rel Y iy
  inner (seteq Y Y' iy iy' f g i) =
    Ω₀≡ {A = Rel Y iy} {B = Rel Y' iy'} (transferRel f g) (transferRel g f) i
  inner (glue P d h) = glue₀ P d (λ p → inner (h p))
  inner (glue-β P d h p i) = glue₀-β P d (λ p → inner (h p)) p i
  inner (sep P d x y k i) = sep₀ P d (inner x) (inner y) (λ p j → inner (k p j)) i
  inner (trunc x y p q i j) =
    isSetHProp♯ ℓ ℓ (inner x) (inner y) (λ k → inner (p k)) (λ k → inner (q k)) i j
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module InnerExt (X : Type ℓ) (r : X → V♯ → Ω₀ ℓ) (X' : Type ℓ) (r' : X' → V♯ → Ω₀ ℓ) (H : (x : X) → ∥ Σ[ x' ∶ X' ] (r' x' ≡ r x) ∥♯[ ℓ ]) (H' : (x' : X') → ∥ Σ[ x ∶ X ] (r x ≡ r' x') ∥♯[ ℓ ]) where
```
</summary>
<div class="submodule-fold-content">

```agda
  fwd : (Y : Type ℓ) (iy : Y → V♯) → ⟨ Inner.Rel X r Y iy ⟩♯ → ⟨ Inner.Rel X' r' Y iy ⟩♯
  fwd Y iy (a , b) = a' , b'
    where
    a' : (x' : X') → ((Σ[ y ∶ Y ] ⟨ r' x' (iy y) ⟩♯) → ⊥₀) → ⊥₀
    a' x' k = rec♯ ⊥ₚ null⊥₀
      (λ v → a (v .fst) λ u → k (u .fst , subst (λ R → ⟨ R (iy (u .fst)) ⟩♯) (v .snd) (u .snd)))
      (H' x')
    b' : (y : Y) → ((Σ[ x' ∶ X' ] ⟨ r' x' (iy y) ⟩♯) → ⊥₀) → ⊥₀
    b' y k = b y λ u → rec♯ ⊥ₚ null⊥₀
      (λ v → k (v .fst , subst (λ R → ⟨ R (iy y) ⟩♯) (sym (v .snd)) (u .snd)))
      (H (u .fst))

  innerExt→ : (y : V♯) → ⟨ Inner.inner X r y ⟩♯ → ⟨ Inner.inner X' r' y ⟩♯
  innerExt→ = elimProp (λ y → isPropΠ λ _ → ⟨ Inner.inner X' r' y .fst ⟩isProp)
    (λ Y iy _ → fwd Y iy)
    (λ P d h ih s p → ih p (s p))
```

</div>
</details>

```agda
private
  innerExt : (X : Type ℓ) (r : X → V♯ → Ω₀ ℓ) (X' : Type ℓ) (r' : X' → V♯ → Ω₀ ℓ)
             (H  : (x : X) → ∥ Σ[ x' ∶ X' ] (r' x' ≡ r x) ∥♯[ ℓ ])
             (H' : (x' : X') → ∥ Σ[ x ∶ X ] (r x ≡ r' x') ∥♯[ ℓ ])
           → (y : V♯) → Inner.inner X r y ≡ Inner.inner X' r' y
  innerExt X r X' r' H H' y =
    Ω₀≡ (InnerExt.innerExt→ X r X' r' H H' y) (InnerExt.innerExt→ X' r' X r H' H y)
```

```agda
infix 20 _~_
_~_ : V♯ → V♯ → Ω₀ ℓ
sett X ix ~ y = Inner.inner X (λ x → ix x ~_) y
seteq X X' ix ix' f g i ~ y =
  innerExt X (λ x → ix x ~_) X' (λ x' → ix' x' ~_) H H' y i
  where
  H : (x : X) → ∥ Σ[ x' ∶ X' ] ((ix' x' ~_) ≡ (ix x ~_)) ∥♯[ ℓ ]
  H x = localRec (f x)
    where
    localRec : ∥ fiber ix' (ix x) ∥♯[ ℓ ] → ∥ Σ[ x' ∶ X' ] ((ix' x' ~_) ≡ (ix x ~_)) ∥♯[ ℓ ]
    localRec ∣ x' , p ∣♯ = ∣ x' , (λ j z → p j ~ z) ∣♯
    localRec (squash♯ s t j) = squash♯ (localRec s) (localRec t) j
    localRec (dense♯ P d h) = dense♯ P d (λ p → localRec (h p))
  H' : (x' : X') → ∥ Σ[ x ∶ X ] ((ix x ~_) ≡ (ix' x' ~_)) ∥♯[ ℓ ]
  H' x' = localRec (g x')
    where
    localRec : ∥ fiber ix (ix' x') ∥♯[ ℓ ] → ∥ Σ[ x ∶ X ] ((ix x ~_) ≡ (ix' x' ~_)) ∥♯[ ℓ ]
    localRec ∣ x , p ∣♯ = ∣ x , (λ j z → p j ~ z) ∣♯
    localRec (squash♯ s t j) = squash♯ (localRec s) (localRec t) j
    localRec (dense♯ P d h) = dense♯ P d (λ p → localRec (h p))
glue P d h ~ y = glue₀ P d (λ p → h p ~ y)
glue-β P d h p i ~ y = glue₀-β P d (λ p → h p ~ y) p i
sep P d x x' k i ~ y = sep₀ P d (x ~ y) (x' ~ y) (λ p j → k p j ~ y) i
trunc x x' p q i j ~ y = isSetHProp♯ ℓ ℓ (x ~ y) (x' ~ y) (λ k → p k ~ y) (λ k → q k ~ y) i j
```

```agda
private
  ~glue : (x : V♯) (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
        → (x ~ glue P d h) ≡ glue₀ P d (λ p → x ~ h p)
  ~glue = elimProp (λ x → isPropΠ3 λ P d h → isSetHProp♯ ℓ ℓ _ _)
    (λ X ix _ P d h → refl)
    (λ Q e h' ih P d h →
      cong (glue₀ Q e) (funExt λ q → ih q P d h)
      ∙ Ω₀≡ (λ s p q → s q p) (λ s q p → s p q))

  ~refl : (x : V♯) → ⟨ x ~ x ⟩♯
  ~refl = elimProp (λ x → ⟨ (x ~ x) .fst ⟩isProp)
    (λ X ix ih → (λ x k → k (x , ih x)) , (λ x k → k (x , ih x)))
    (λ P d h ih p → subst ⟨_⟩♯ (sym (~glue (h p) P d h))
       (λ p' → subst (λ z → ⟨ h p ~ z ⟩♯) (cong h (⟨ P ⟩isProp p p')) (ih p)))
```

```agda
≡→~ : {x y : V♯} → x ≡ y → ⟨ x ~ y ⟩♯
≡→~ {x} p = subst (λ z → ⟨ x ~ z ⟩♯) p (~refl x)

~→≡ : (x y : V♯) → ⟨ x ~ y ⟩♯ → x ≡ y
~→≡ = elimProp (λ x → isPropΠ2 λ y _ → trunc x y) settCase glueCase
  where
  glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) (y : V♯) → ⟨ h p ~ y ⟩♯ → h p ≡ y)
           → (y : V♯) → ⟨ glue P d h ~ y ⟩♯ → glue P d h ≡ y
  glueCase P d h ih y s = sep P d (glue P d h) y λ p → glue-β P d h p ∙ ih p y (s p)

  settCase : (X : Type ℓ) (ix : X → V♯)
           → ((x : X) (y : V♯) → ⟨ ix x ~ y ⟩♯ → ix x ≡ y)
           → (y : V♯) → ⟨ sett X ix ~ y ⟩♯ → sett X ix ≡ y
  settCase X ix ih = elimProp (λ y → isPropΠ λ _ → trunc _ y) settsett settglue
    where
    settsett : (Y : Type ℓ) (iy : Y → V♯) → ((y : Y) → ⟨ sett X ix ~ iy y ⟩♯ → sett X ix ≡ iy y)
             → ⟨ sett X ix ~ sett Y iy ⟩♯ → sett X ix ≡ sett Y iy
    settsett Y iy _ (a , b) = seteq X Y ix iy fw bw
      where
      fw : (x : X) → ∥ fiber iy (ix x) ∥♯[ ℓ ]
      fw x = dense♯ ∥ Σ[ y ∶ Y ] ⟨ ix x ~ iy y ⟩♯ ∥ₚ (λ k → a x λ u → k ∣ u ∣₁)
        (rec₁ squash♯ λ u → ∣ u .fst , sym (ih x (iy (u .fst)) (u .snd)) ∣♯)
      bw : (y : Y) → ∥ fiber ix (iy y) ∥♯[ ℓ ]
      bw y = dense♯ ∥ Σ[ x ∶ X ] ⟨ ix x ~ iy y ⟩♯ ∥ₚ (λ k → b y λ u → k ∣ u ∣₁)
        (rec₁ squash♯ λ u → ∣ u .fst , ih (u .fst) (iy y) (u .snd) ∣♯)
    settglue : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → ⟨ sett X ix ~ h p ⟩♯ → sett X ix ≡ h p)
             → ⟨ sett X ix ~ glue P d h ⟩♯ → sett X ix ≡ glue P d h
    settglue P d h ihy s = sep P d (sett X ix) (glue P d h) λ p → ihy p (s p) ∙ sym (glue-β P d h p)

≡≃~ : (x y : V♯) → (x ≡ y) ≃ ⟨ x ~ y ⟩♯
≡≃~ x y = propBiimpl→Equiv (trunc x y) ⟨ (x ~ y) .fst ⟩isProp ≡→~ (~→≡ x y)

locallySmall : (x y : V♯) → hasSize ℓ (Path♯ x y)
locallySmall x y = (x ~ y) .fst , ≡≃~ x y
```

```agda
private
  ∈sett≃ : (z : V♯) (X : Type ℓ) (ix : X → V♯)
         → (z ∈ᵗ sett X ix) ≃ ⟨ nn (Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) ⟩♯
  ∈sett≃ z X ix = propBiimpl→Equiv squash♯ (isPropΠ λ _ → isProp⊥) to from
    where
    to : z ∈ᵗ sett X ix → ((Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) → ⊥₀) → ⊥₀
    to m k = rec♯ ⊥ₚ null⊥₀ (λ u → k (u .fst , ≡→~ (u .snd))) m
    from : (((Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) → ⊥₀) → ⊥₀) → z ∈ᵗ sett X ix
    from nnu = dense♯ ∥ Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯ ∥ₚ (λ k → nnu λ u → k ∣ u ∣₁)
      (rec₁ squash♯ λ u → ∣ u .fst , ~→≡ _ _ (u .snd) ∣♯)
```

`-- perf:` `∈-small`{.Agda} is sealed where it is born: transparent, its `elimProp`{.Agda} body unfolded at every comparison of small memberships between projected members, and one consumer went from 0.4 s to 9.7 s.

```agda
opaque
  ∈-small : (z v : V♯) → hasSize ℓ ((z ∈ v) .fst)
  ∈-small z = elimProp (λ v → isPropHasSize ℓ ((z ∈ v) .fst))
    (λ X ix _ → nn (Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) .fst , ∈sett≃ z X ix)
    (λ P d h ih → (∀[ p ∶ ⟨ P ⟩ ] ih p .fst) , equivΠCod λ p → ih p .snd)

∈-smallNull : (z v : V♯) → isNull ℓ (∈-small z v .fst)
∈-smallNull z v P d f = equivFun e ((z ∈ v) .snd P d λ p → invEq e (f p))
  where e = ∈-small z v .snd
```

```agda
isPresented : V♯ → hProp (ℓ-suc ℓ)
isPresented v = ∥ Σ[ X ∶ Type ℓ ] Σ[ ix ∶ (X → V♯) ] (sett X ix ≡ v) ∥♯ₚ[ ℓ ]

presented : (v : V♯) → ⟨ isPresented v ⟩
presented = elimProp (λ v → isPresented v .snd)
  (λ X ix _ → ∣ X , ix , refl ∣♯)
  (λ P d h ih → null∥∥♯ _ P d λ p →
     subst (λ v → ⟨ isPresented v ⟩) (sym (glue-β P d h p)) (ih p))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (φ : V♯ → Ω₀ ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Sub : (X : Type ℓ) → (X → V♯) → Type ℓ
    Sub X ix = Σ[ x ∶ X ] ⟨ φ (ix x) ⟩♯

    transfer₀ : {X Y : Type ℓ} {ix : X → V♯} {iy : Y → V♯}
              → ((x : X) → ∥ fiber iy (ix x) ∥♯[ ℓ ])
              → (u : Sub X ix) → ∥ fiber (λ (t : Sub Y iy) → iy (t .fst)) (ix (u .fst)) ∥♯[ ℓ ]
    transfer₀ f u = map♯
      (λ v → (v .fst , subst (λ w → ⟨ φ w ⟩♯) (sym (v .snd)) (u .snd)) , v .snd) (f (u .fst))

  separate₀ : V♯ → V♯
  separate₀ (sett X ix) = sett (Sub X ix) (λ u → ix (u .fst))
  separate₀ (seteq X Y ix iy f g i) =
    seteq (Sub X ix) (Sub Y iy) (λ u → ix (u .fst)) (λ u → iy (u .fst)) (transfer₀ f) (transfer₀ g) i
  separate₀ (glue P d h) = glue P d (λ p → separate₀ (h p))
  separate₀ (glue-β P d h p i) = glue-β P d (λ p → separate₀ (h p)) p i
  separate₀ (sep P d x y k i) = sep P d (separate₀ x) (separate₀ y) (λ p j → separate₀ (k p j)) i
  separate₀ (trunc x y p q i j) =
    trunc (separate₀ x) (separate₀ y) (λ k → separate₀ (p k)) (λ k → separate₀ (q k)) i j

  separate₀→ : (z v : V♯) → z ∈ᵗ separate₀ v → (z ∈ᵗ v) × ⟨ φ z ⟩♯
  separate₀→ z = elimProp (λ v → isPropΠ λ _ → isProp× (isProp∈ z v) ⟨ φ z .fst ⟩isProp)
    settCase glueCase
    where
    settCase : (X : Type ℓ) (ix : X → V♯) → _ → z ∈ᵗ separate₀ (sett X ix) → (z ∈ᵗ sett X ix) × ⟨ φ z ⟩♯
    settCase X ix _ = rec♯ ((z ∈ sett X ix) .fst ∧ φ z .fst)
      (null∧ ℓ ((z ∈ sett X ix) .fst) (φ z .fst) ((z ∈ sett X ix) .snd) (φ z .snd))
      λ u → ∣ u .fst .fst , u .snd ∣♯ , subst (λ w → ⟨ φ w ⟩♯) (u .snd) (u .fst .snd)
    glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → z ∈ᵗ separate₀ (h p) → (z ∈ᵗ h p) × ⟨ φ z ⟩♯)
             → z ∈ᵗ separate₀ (glue P d h) → (z ∈ᵗ glue P d h) × ⟨ φ z ⟩♯
    glueCase P d h ih m = (λ p → ih p (m p) .fst) , φ z .snd P d (λ p → ih p (m p) .snd)

  separate₀← : (z v : V♯) → z ∈ᵗ v → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ v
  separate₀← z = elimProp (λ v → isPropΠ2 λ _ _ → isProp∈ z (separate₀ v)) settCase glueCase
    where
    settCase : (X : Type ℓ) (ix : X → V♯) → _ → z ∈ᵗ sett X ix → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ (sett X ix)
    settCase X ix _ m q = map♯ (λ u → (u .fst , subst (λ w → ⟨ φ w ⟩♯) (sym (u .snd)) q) , u .snd) m
    glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → z ∈ᵗ h p → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ (h p))
             → z ∈ᵗ glue P d h → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ (glue P d h)
    glueCase P d h ih m q p = ih p (m p) q
```

</div>
</details>
