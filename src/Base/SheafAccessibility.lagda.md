```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Base.SheafAccessibility where
```

<!--en-->
# Sheafified accessibility
<!--zh-->
# 层化可及性
<!--ja-->
# 層化された到達可能性
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( isDense; isNull; isSheaf; glueSheaf; glueSheaf-β; sepSheaf )
```

```agda
private variable ℓa ℓr ℓy ℓz : Level
```

<!--en-->
This chapter defines accessibility that also glues along dense propositions, the type `Acc♯`{.Agda}, and the well-foundedness `WellFounded♯`{.Agda} built from it. It proves recursion into families of sheaves, induction into null propositions, and the fact that such a well-founded relation admits no infinite descent.
<!--zh-->
本章定义同样沿稠密命题粘合的可及性 `Acc♯`{.Agda}，以及由它得到的良基性 `WellFounded♯`{.Agda}。本章证明到层族的递归和到零化命题的归纳，并证明这种良基关系不允许无穷下降。
<!--ja-->
本章は、稠密命題に沿っても貼り合わされる到達可能性 `Acc♯`{.Agda} と、それから得られる整礎性 `WellFounded♯`{.Agda} を定義する。層の族への再帰と零化命題への帰納を示し、この種の整礎関係が無限降下を許さないことを示す。
<!--/-->

```agda
open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
open import Cubical.Foundations.HLevels using ( isPropΠ2 )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Sheafified {A : Type ℓa} (_<_ : A → A → Type ℓr) (ℓ₀ : Level) where
```
</summary>
<div class="submodule-fold-content">

```agda
  data Acc♯ : A → Type (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀)) where
    acc    : {x : A} → ((y : A) → y < x → Acc♯ y) → Acc♯ x
    glue   : {x : A} (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → Acc♯ x) → Acc♯ x
    glue-β : {x : A} (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → Acc♯ x) (p : ⟨ P ⟩)
           → glue P d h ≡ h p
    sep    : {x : A} (P : hProp ℓ₀) → isDense P → (a b : Acc♯ x) → (⟨ P ⟩ → a ≡ b) → a ≡ b
    trunc  : {x : A} → isSet (Acc♯ x)

  WellFounded♯ : Type (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀))
  WellFounded♯ = (x : A) → Acc♯ x
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Rec {Y : A → Type ℓy} (setY : (x : A) → isSet (Y x)) (sY : (x : A) → isSheaf ℓ₀ (Y x))
             (step : (x : A) → ((y : A) → y < x → Y y) → Y x) where
```
</summary>
<div class="submodule-fold-content">

```agda
    rec : {x : A} → Acc♯ x → Y x
    rec {x} (acc f) = step x (λ y r → rec (f y r))
    rec {x} (glue P d h) = glueSheaf (sY x) P d (λ p → rec (h p))
    rec {x} (glue-β P d h p i) = glueSheaf-β (sY x) P d (λ p → rec (h p)) p i
    rec {x} (sep P d a b k i) = sepSheaf (sY x) P d (rec a) (rec b) (λ p j → rec (k p j)) i
    rec {x} (trunc a b p q i j) = setY x (rec a) (rec b) (cong rec p) (cong rec q) i j
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module ElimProp {Z : {x : A} → Acc♯ x → Type ℓz} (pZ : {x : A} (a : Acc♯ x) → isProp (Z a))
    (acc* : {x : A} (f : (y : A) → y < x → Acc♯ y) → ((y : A) (r : y < x) → Z (f y r)) → Z (acc f))
    (glue* : {x : A} (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → Acc♯ x)
           → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h)) where
```
</summary>
<div class="submodule-fold-content">

```agda
    elim : {x : A} (a : Acc♯ x) → Z a
    elim (acc f) = acc* f (λ y r → elim (f y r))
    elim (glue P d h) = glue* P d h (λ p → elim (h p))
    elim (glue-β P d h p i) =
      isProp→PathP (λ i → pZ (glue-β P d h p i)) (glue* P d h (λ p → elim (h p))) (elim (h p)) i
    elim (sep P d a b k i) = isProp→PathP (λ i → pZ (sep P d a b k i)) (elim a) (elim b) i
    elim (trunc a b p q i j) =
      isProp→SquareP (λ i j → pZ (trunc a b p q i j))
        (λ _ → elim a) (λ _ → elim b) (cong elim p) (cong elim q) i j
```

</div>
</details>

```agda
  isPropAcc♯ : {x : A} → isProp (Acc♯ x)
  isPropAcc♯ a = ElimProp.elim {Z = λ {y} a → (b : Acc♯ y) → a ≡ b}
    (λ a → isPropΠ λ b → trunc a b) accCase glueCase a
    where
    accCase : {x : A} (f : (y : A) → y < x → Acc♯ y)
            → ((y : A) (r : y < x) (b : Acc♯ y) → f y r ≡ b) → (b : Acc♯ x) → acc f ≡ b
    accCase {x} f ihf = go
      where
      go : (b : Acc♯ x) → acc f ≡ b
      go (acc g) = cong acc (funExt λ y → funExt λ r → ihf y r (g y r))
      go (glue P d k) = sep P d (acc f) (glue P d k) λ p → go (k p) ∙ sym (glue-β P d k p)
      go (glue-β P d k p i) =
        isProp→PathP (λ i → trunc (acc f) (glue-β P d k p i))
          (sep P d (acc f) (glue P d k) λ p → go (k p) ∙ sym (glue-β P d k p)) (go (k p)) i
      go (sep P d a b k i) = isProp→PathP (λ i → trunc (acc f) (sep P d a b k i)) (go a) (go b) i
      go (trunc a b p q i j) =
        isProp→SquareP (λ i j → trunc (acc f) (trunc a b p q i j))
          (λ _ → go a) (λ _ → go b) (cong go p) (cong go q) i j
    glueCase : {x : A} (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → Acc♯ x)
             → ((p : ⟨ P ⟩) (b : Acc♯ x) → h p ≡ b) → (b : Acc♯ x) → glue P d h ≡ b
    glueCase P d h ih b = sep P d (glue P d h) b λ p → glue-β P d h p ∙ ih p b
```

```agda
  access : {x : A} → Acc♯ x → (y : A) → y < x → Acc♯ y
  access (acc f) y r = f y r
  access (glue P d h) y r = glue P d (λ p → access (h p) y r)
  access (glue-β P d h p i) y r = glue-β P d (λ p → access (h p) y r) p i
  access (sep P d a b k i) y r = sep P d (access a y r) (access b y r) (λ p j → access (k p j) y r) i
  access (trunc a b p q i j) y r =
    trunc (access a y r) (access b y r) (λ k → access (p k) y r) (λ k → access (q k) y r) i j
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module RecLaw {Y : A → Type ℓy} (setY : (x : A) → isSet (Y x)) (sY : (x : A) → isSheaf ℓ₀ (Y x))
                (step : (x : A) → ((y : A) → y < x → Y y) → Y x) where
```
</summary>
<div class="submodule-fold-content">

```agda
    open Rec setY sY step using ( rec )

    rec-eq : {x : A} (a : Acc♯ x) → rec a ≡ step x (λ y r → rec (access a y r))
    rec-eq {x} a = cong rec (isPropAcc♯ a (acc (access a)))
```

</div>
</details>

```agda
  induction : (wf : WellFounded♯) (Z : A → hProp ℓz) → ((x : A) → isNull ℓ₀ (Z x))
            → ((x : A) → ((y : A) → y < x → ⟨ Z y ⟩) → ⟨ Z x ⟩) → (x : A) → ⟨ Z x ⟩
  induction wf Z nZ step x = go (wf x)
    where
    go : {x : A} → Acc♯ x → ⟨ Z x ⟩
    go = ElimProp.elim {Z = λ {x} _ → ⟨ Z x ⟩} (λ {x} _ → ⟨ Z x ⟩isProp)
      (λ {x} f ih → step x ih) (λ {x} P d h ih → nZ x P d ih)

  isNullAcc♯ : (x : A) → isNull ℓ₀ (Acc♯ x , isPropAcc♯)
  isNullAcc♯ x P d f = glue P d f
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ where
```
</summary>
<div class="submodule-fold-content">

```agda
    open import Cubical.Induction.WellFounded using ( Acc; acc )
    fromAcc : {x : A} → Acc _<_ x → Acc♯ x
    fromAcc (Acc.acc r) = acc (λ y s → fromAcc (r y s))
```

</div>
</details>

```agda
  no-descent : WellFounded♯ → (f : ℕ → A) → ((n : ℕ) → f (suc n) < f n) → ⊥₀
  no-descent wf f desc = induction wf Avoid nullAvoid step (f zero) zero refl
    where
    Avoid : A → hProp ℓa
    Avoid x = ((n : ℕ) → f n ≡ x → ⊥₀) , isPropΠ2 λ _ _ → isProp⊥
    nullAvoid : (x : A) → isNull ℓ₀ (Avoid x)
    nullAvoid x P d g n e = ⊥₀-rec (d λ p → g p n e)
    step : (x : A) → ((y : A) → y < x → ⟨ Avoid y ⟩) → ⟨ Avoid x ⟩
    step x ih n e = ih (f (suc n)) (subst (f (suc n) <_) e (desc n)) (suc n) refl
```

</div>
</details>

