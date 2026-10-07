```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The set of fixed-length environments
<!--zh-->
# 定长环境之集
<!--ja-->
# 固定長環境の集合
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.EnvironmentSet {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; isSheaf; glueSheaf; glueSheaf-β
        ; sepSheaf; module Connectives )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _≐_; _∧̇_; ∃̇_ )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; isSheafV♯; extensionality )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( Path♯; nullPath; #_ )
open import V.Coding {ℓ} Ωr using ( pr; #-inj′; #mono; pr-inj )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; nullIsL; isL-trans; IsOrd; Lset; Lset-mono )
open import L.Ordinal {ℓ} Ωr using ( boundingOrd; ∈#-elim )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Coding.Environment {ℓ} Ωr using ( env )
open import L.Coding.CodeConstructibility {ℓ} Ωr using ( envL )
open import L.Coding.Model {ℓ} Ωr using ( envOverAt; svAt; domAt; valuesInAt; pairsInAt; inDomAt; prʟ; prʟ-fst; svAt-in; svAt-out; inDomAt-adequate; appAt-adequate; domAt-in; valuesInAt-out; envOver-sv; envOver-dom; envOver-values; envOver-pairs; pairsIn-in; pairsIn-out )
open import L.Coding.Expressions {ℓ} Ωr using ( numL )
open import Cubical.Data.FinData using ( inj-toℕ )
open import Cubical.Foundations.Isomorphism using ( isoToIsEquiv )

open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )

open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open Classical (ΩResizing→Resizing Ωr) using ( extract )

module ModelL = FOL.ZFModel 𝒮ʟ

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )

private
  PathΩ : V♯ → V♯ → Ω♯ ℓ
  PathΩ x y = Path♯ x y , nullPath x y

  recΩ : ∀ {ℓx} {X : Type ℓx} (Q : Ω♯ ℓ) → (X → ⟨ Q ⟩♯) → ∥ X ∥♯[ ℓ ] → ⟨ Q ⟩♯
  recΩ (Q , nQ) f t = rec♯ Q nQ f t

  isSheafS : isSheaf ℓ S
  isSheafS P d = isoToIsEquiv (iso (λ y _ → y) g sec ret)
    where
    g : (⟨ P ⟩ → S) → S
    g k = glueSheaf isSheafV♯ P d (λ p → k p .fst)
        , nullIsL _ P d λ p →
            subst (λ w → ⟨ isL w ⟩) (sym (glueSheaf-β isSheafV♯ P d (λ p → k p .fst) p)) (k p .snd)
    sec : (k : ⟨ P ⟩ → S) → (λ _ → g k) ≡ k
    sec k = funExt λ p → Σ≡Prop (λ v → isL v .snd) (glueSheaf-β isSheafV♯ P d (λ p → k p .fst) p)
    ret : (w : S) → g (λ _ → w) ≡ w
    ret w = Σ≡Prop (λ v → isL v .snd)
      (sepSheaf isSheafV♯ P d _ _ λ p → glueSheaf-β isSheafV♯ P d (λ _ → w .fst) p)
```


## A stage under a small family

```agda
stageFor : (X : Type ℓ) (f : X → S)
         → Σ[ β ∶ V♯ ] (IsOrd β × ((x : X) → (f x) .fst ∈ᵗ Lset β))
stageFor X f = β , (oβ , mem)
  where
  b = boundingOrd X (λ x → stage ((f x) .fst) (f x .snd))
        (λ x → stage-ord ((f x) .fst) (f x .snd))
  β = b .fst
  oβ : IsOrd β
  oβ = b .snd .fst
  mem : (x : X) → (f x) .fst ∈ᵗ Lset β
  mem x = Lset-mono {α = β} {β = stage ((f x) .fst) (f x .snd)} (b .snd .snd x)
            (stage-mem ((f x) .fst) (f x .snd))
```

## One environment, as an element of the model

```agda
module _ (B : S) where
  private
    ix : ⟪ B .fst ⟫ → S
    ix m = ⟪ B .fst ⟫↪ m
         , isL-trans (member (B .fst) m) (B .snd)

  Ix : ℕ → Type ℓ
  Ix n = Fin n → ⟪ B .fst ⟫

  opaque
    envSL : {n : ℕ} (g : Ix n) → ⟨ isL (env (λ i → (ix (g i)) .fst)) ⟩
    envSL {n} g = envL β oβ (λ i → (ix (g i)) .fst) mem
      where
      pairs : Lift {ℓ-zero} {ℓ} (Fin n) → S
      pairs i = prʟ (numeralL (toℕ (lower i))) (ix (g (lower i)))

      sf : Σ[ b ∶ V♯ ] (IsOrd b
         × ((i : Lift {ℓ-zero} {ℓ} (Fin n)) → (pairs i) .fst ∈ᵗ Lset b))
      sf = stageFor (Lift {ℓ-zero} {ℓ} (Fin n)) pairs

      β : V♯
      β = sf .fst

      oβ : IsOrd β
      oβ = sf .snd .fst

      mem : (i : Fin n) → pr (# (toℕ i)) ((ix (g i)) .fst) ∈ᵗ Lset β
      mem i = subst (_∈ᵗ Lset β)
        (prʟ-fst (numeralL (toℕ i)) (ix (g i))
          ∙ cong₂ pr (numeralL-fst (toℕ i)) refl)
        (sf .snd .snd (lift i))

  envS : {n : ℕ} → Ix n → S
  envS g = env (λ i → (ix (g i)) .fst) , envSL g
```

## Separating the environment set

```agda
  private
    nn : ℕ → S
    nn k = # k , numL k

  envFo : (n : ℕ) → Formula S 1
  envFo n = ∃̇ (∃̇ ( (var (suc zero) ≐ con (nn n))
                 ∧̇ ((var zero ≐ con B)
                 ∧̇ envOverAt (suc (suc zero)) (suc zero) zero) ))

  private
    sf : (n : ℕ) → Σ[ β ∶ V♯ ] (IsOrd β × ((g : Ix n) → (envS g) .fst ∈ᵗ Lset β))
    sf n = stageFor (Ix n) envS

    amb : (n : ℕ) → S
    amb n = LsetS (sf n .fst) (sf n .snd .fst)

  opaque
    envSet : (n : ℕ) → S
    envSet n = hasSeparationL (amb n) (envFo n) .fst .fst

    envSet-mem : (n : ℕ) (x : S)
               → (x ∈ˢ envSet n) ≡ ((x ∈ˢ amb n) ∧̃ ((x ∷ []) ⊨ envFo n))
    envSet-mem n = hasSeparationL (amb n) (envFo n) .fst .snd
```

## Every environment is in it

```agda
  module _ {n : ℕ} (g : Ix n) where
    private
      out : (s : V♯) → s ∈ᵗ (envS g) .fst
          → ∥ (Σ[ i ∶ Fin n ] (pr (# (toℕ i)) ((ix (g i)) .fst) ≡ s)) ∥♯[ ℓ ]
      out s = map♯ (λ t → lower (t .fst) , t .snd)

      into : (i : Fin n) → pr (# (toℕ i)) ((ix (g i)) .fst) ∈ᵗ (envS g) .fst
      into i = ∣ lift i , refl ∣♯

      val∈ : (i : Fin n) → (ix (g i)) .fst ∈ᵗ B .fst
      val∈ i = member (B .fst) (g i)

      δ : Vec S 3
      δ = B ∷ nn n ∷ envS g ∷ []

      E : Fin 3
      E = suc (suc zero)

    envOver : ⟨ δ ⊨ envOverAt E (suc zero) zero ⟩♯
    envOver = sv , (dom , (vals , pairs))
      where
      sv : ⟨ δ ⊨ svAt E ⟩♯
      sv = svAt-in E δ (λ x y y' p q →
        recΩ (PathΩ (y .fst) (y' .fst))
          (λ ti → recΩ (PathΩ (y .fst) (y' .fst))
            (λ tj → sym (pr-inj (ti .snd) .snd)
               ∙ cong (λ k → (ix (g k)) .fst)
                   (inj-toℕ (#-inj′ (pr-inj (ti .snd) .fst ∙ sym (pr-inj (tj .snd) .fst))))
               ∙ pr-inj (tj .snd) .snd)
            (out (pr (x .fst) (y' .fst)) q))
          (out (pr (x .fst) (y .fst)) p))

      dom : ⟨ δ ⊨ domAt E (suc zero) ⟩♯
      dom x = fwd , bwd
        where
        fwd : ⟨ (x ∷ δ) ⊨ inDomAt (suc E) zero ⟩♯ → x .fst ∈ᵗ (# n)
        fwd hd = recΩ (x .fst ∈ (# n))
          (λ ty → recΩ (x .fst ∈ (# n))
            (λ ti → subst (_∈ᵗ (# n)) (pr-inj (ti .snd) .fst)
                   (#mono (toℕ (ti .fst)) n (toℕ<n (ti .fst))))
            (out (pr (x .fst) (ty .fst .fst)) (ty .snd)))
          (subst ⟨_⟩♯ (inDomAt-adequate (suc E) zero (x ∷ δ)) hd)

        bwd : x .fst ∈ᵗ (# n) → ⟨ (x ∷ δ) ⊨ inDomAt (suc E) zero ⟩♯
        bwd hx = subst ⟨_⟩♯ (sym (inDomAt-adequate (suc E) zero (x ∷ δ)))
          (map♯
            (λ t →
              ix (g (fromℕ' n (t .fst) (t .snd .fst)))
              , subst (λ w → pr w ((ix (g (fromℕ' n (t .fst) (t .snd .fst)))) .fst)
                                 ∈ᵗ (envS g) .fst)
                  (cong #_ (toFromId' n (t .fst) (t .snd .fst)) ∙ sym (t .snd .snd))
                  (into (fromℕ' n (t .fst) (t .snd .fst))))
            (∈#-elim n (x .fst) hx))

      vals : ⟨ δ ⊨ valuesInAt E zero ⟩♯
      vals x y hp = recΩ (y .fst ∈ B .fst)
        (λ t → subst (_∈ᵗ B .fst) (pr-inj (t .snd) .snd) (val∈ (t .fst)))
        (out (pr (x .fst) (y .fst))
          (subst ⟨_⟩♯ (appAt-adequate (suc (suc E)) (suc zero) zero (y ∷ x ∷ δ))
            hp))

      pairs : ⟨ δ ⊨ pairsInAt E (suc zero) zero ⟩♯
      pairs = pairsIn-in E (suc zero) zero δ
        (λ s s∈ → map♯
          (λ t → nn (toℕ (t .fst))
             , ( ix (g (t .fst))
               , ( #mono (toℕ (t .fst)) n (toℕ<n (t .fst))
                 , (val∈ (t .fst) , sym (t .snd)) ) ))
          (out (s .fst) s∈))

    envSetIn : ⟨ (envS g ∷ []) ⊨ envFo n ⟩♯
    envSetIn = ∣ nn n , ∣ B , (refl , (refl , envOver)) ∣♯ ∣♯
```

## Recovering an environment from a member

```agda
  module Recover (n : ℕ) {k : ℕ} (γ : Vec S k) (Ei di bi : Fin k)
    (qd : (lookup di γ) .fst ≡ # n) (qb : (lookup bi γ) .fst ≡ B .fst)
    (h : ⟨ γ ⊨ envOverAt Ei di bi ⟩♯)
    where
    private
      e : S
      e = lookup Ei γ

      Entry : Fin n → Type (ℓ-suc ℓ)
      Entry i = Σ[ y ∶ S ] pr (# (toℕ i)) (y .fst) ∈ᵗ e .fst

      EntryP : Fin n → S → hProp (ℓ-suc ℓ)
      EntryP i y = (pr (# (toℕ i)) (y .fst) ∈ e .fst) .fst

      entryUnique : (i : Fin n) (y y' : S) → ⟨ EntryP i y ⟩ → ⟨ EntryP i y' ⟩ → y ≡ y'
      entryUnique i y y' p p' =
        Σ≡Prop (λ v → (isL v) .snd)
          (svAt-out Ei γ (envOver-sv Ei di bi γ h)
            (nn (toℕ i)) y y' p p')

      entry : (i : Fin n) → Entry i
      entry i = extract isSheafS (EntryP i) (λ y → (pr (# (toℕ i)) (y .fst) ∈ e .fst) .snd)
        (entryUnique i)
        (domAt-in Ei di γ (envOver-dom Ei di bi γ h)
          (nn (toℕ i)) (subst ((# (toℕ i)) ∈ᵗ_) (sym qd)
            (#mono (toℕ i) n (toℕ<n i))))

      fib : (i : Fin n) → Σ[ m ∶ ⟪ B .fst ⟫ ] (⟪ B .fst ⟫↪ m ≡ (entry i .fst) .fst)
      fib i = ∈-asFiber
        (subst ((entry i .fst) .fst ∈ᵗ_) qb
          (valuesInAt-out Ei bi γ (envOver-values Ei di bi γ h)
            (nn (toℕ i)) (entry i .fst) (entry i .snd)))

    g : Ix n
    g i = fib i .fst

    private
      val≡ : (i : Fin n) → (ix (g i)) .fst ≡ (entry i .fst) .fst
      val≡ i = fib i .snd

      fwd : (w : V♯) → w ∈ᵗ (envS g) .fst → w ∈ᵗ e .fst
      fwd w = recΩ (w ∈ e .fst)
        (λ t → subst (_∈ᵗ e .fst)
               (cong (pr (# (toℕ (lower (t .fst))))) (sym (val≡ (lower (t .fst)))) ∙ t .snd)
               (entry (lower (t .fst)) .snd))

      bwd : (w : V♯) → w ∈ᵗ e .fst → w ∈ᵗ (envS g) .fst
      bwd w hw = recΩ (w ∈ (envS g) .fst)
        (λ t₁ → recΩ (w ∈ (envS g) .fst)
          (λ t₂ →
            let u = t₁ .fst
                v = t₁ .snd .fst
                u∈ = t₁ .snd .snd .fst
                eq = t₁ .snd .snd .snd .snd
                m = t₂ .fst
                m<n = t₂ .snd .fst
                um = t₂ .snd .snd
                i = fromℕ' n m m<n
                iu : # (toℕ i) ≡ u .fst
                iu = cong #_ (toFromId' n m m<n) ∙ sym um
                hv : pr (# (toℕ i)) (v .fst) ∈ᵗ e .fst
                hv = subst (_∈ᵗ e .fst)
                       (eq ∙ cong (λ z → pr z (v .fst)) (sym iu)) hw
                same : v .fst ≡ (entry i .fst) .fst
                same = svAt-out Ei γ (envOver-sv Ei di bi γ h)
                         (nn (toℕ i)) v (entry i .fst) hv (entry i .snd)
            in ∣ lift i , cong (pr (# (toℕ i))) (val≡ i ∙ sym same)
                        ∙ cong (λ z → pr z (v .fst)) iu ∙ sym eq ∣♯)
          (∈#-elim n (t₁ .fst .fst) (subst (t₁ .fst .fst ∈ᵗ_) qd (t₁ .snd .snd .fst))))
        (pairsIn-out Ei di bi γ
          (envOver-pairs Ei di bi γ h)
          (w , isL-trans {x = e .fst} {y = w} hw (e .snd)) hw)

    recovers : e .fst ≡ (envS g) .fst
    recovers = extensionality (e .fst) ((envS g) .fst) bwd fwd

  envSet-in : {n : ℕ} (g : Ix n) → ⟨ envS g ∈ˢ envSet n ⟩♯
  envSet-in {n} g = subst ⟨_⟩♯ (sym (envSet-mem n (envS g)))
    (sf n .snd .snd g , envSetIn g)

  recoverFrom : (n : ℕ) (x d b : S) → d .fst ≡ # n → b .fst ≡ B .fst
              → ⟨ (b ∷ d ∷ x ∷ []) ⊨ envOverAt (suc (suc zero)) (suc zero) zero ⟩♯
              → Σ[ g ∶ Ix n ] (x .fst ≡ (envS g) .fst)
  recoverFrom n x d b qd qb hov =
      Recover.g n (b ∷ d ∷ x ∷ []) (suc (suc zero)) (suc zero) zero qd qb hov
    , Recover.recovers n (b ∷ d ∷ x ∷ []) (suc (suc zero)) (suc zero) zero qd qb hov

  envSet-out : (n : ℕ) (x : S) → ⟨ x ∈ˢ envSet n ⟩♯
             → ∥ (Σ[ g ∶ Ix n ] (x .fst ≡ (envS g) .fst)) ∥♯[ ℓ ]
  envSet-out n x hx = bind♯ (subst ⟨_⟩♯ (envSet-mem n x) hx .snd) (λ t₁ →
    map♯
      (λ t₂ → recoverFrom n x (t₁ .fst) (t₂ .fst)
                (t₂ .snd .fst) (t₂ .snd .snd .fst) (t₂ .snd .snd .snd))
      (t₁ .snd))
```
