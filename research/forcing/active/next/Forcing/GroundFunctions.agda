{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GroundFunctions {ℓ} (𝒮 𝒩 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import Forcing.Coding 𝒮 using ( KPair; Entry )
open import Forcing.FunctionSyntax 𝒮 using ( Relation; Function; Injection; CardinalLE )
import Forcing.Coding
import Forcing.FunctionSyntax
import Forcing.PairProperties
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
private module Model = ZFStructure 𝒩 using ( S; _∈ˢ_; _≈ˢ_ )
private module Codes = Forcing.Coding 𝒩 using ( Entry; KPair )
private module Targets = Forcing.FunctionSyntax 𝒩 using ( CardinalLE; Function; Functional; Injection; Injective; Relation )

module WithEmbedding
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (target-reflect : (x y : Model.S) → ⟨ Model._≈ˢ_ x y ⟩♯ → x ≡ y)
  (target-realize : (x y : Model.S) → x ≡ y → ⟨ Model._≈ˢ_ x y ⟩♯)
  (embed : S → Model.S)
  (injective : (a b : S) → embed a ≡ embed b → a ≡ b)
  (members : (a : S) (x : Model.S) → Model._∈ˢ_ x (embed a)
    ≡ (∃̄[ c ∶ S ] (c ∈ˢ a) ∧̃ Model._≈ˢ_ (embed c) x))
  (image-kpair : (p a b : S) → ⟨ KPair p a b ⟩♯ → ⟨ Codes.KPair (embed p) (embed a) (embed b) ⟩♯) where

  private module Pairs = Forcing.PairProperties.WithEquality 𝒩 target-reflect target-realize using ( kPair-injective )

  image-member : (a b : S) → ⟨ a ∈ˢ b ⟩♯ → ⟨ Model._∈ˢ_ (embed a) (embed b) ⟩♯
  image-member a b member = subst ⟨_⟩♯ (sym (members b (embed a)))
    ∣ a , member , target-realize (embed a) (embed a) refl ∣¬¬

  image-entry : (a b F : S) → ⟨ Entry a b F ⟩♯ → ⟨ Codes.Entry (embed a) (embed b) (embed F) ⟩♯
  image-entry a b F = map¬¬ (λ { (p , hp , pair) → embed p , image-member p F hp , image-kpair p a b pair })

  entry-reading : (A B F : S) → ⟨ Relation A B F ⟩♯ → (x y : Model.S)
    → Codes.Entry x y (embed F) ≡
      (∃̄[ a ∶ S ] ∃̄[ b ∶ S ] Entry a b F ∧̃ (Model._≈ˢ_ (embed a) x ∧̃ Model._≈ˢ_ (embed b) y))
  entry-reading A B F typed x y = Ω♯≡ forward backward
    where
    Result : Ω♯ (ℓ-suc ℓ)
    Result = ∃̄[ a ∶ S ] ∃̄[ b ∶ S ] Entry a b F ∧̃ (Model._≈ˢ_ (embed a) x ∧̃ Model._≈ˢ_ (embed b) y)

    forward : ⟨ Codes.Entry x y (embed F) ⟩♯ → ⟨ Result ⟩♯
    forward = rec¬¬ Result (λ { (q , hq , pair) → rec¬¬ Result
      (λ { (p , hp , same) → rec¬¬ Result
        (λ { (a , rest) → map¬¬ (λ { (b , ha , hb , old-pair) →
          let equal = Pairs.kPair-injective q (embed a) (embed b) x y
                (subst (λ w → ⟨ Codes.KPair w (embed a) (embed b) ⟩♯)
                  (target-reflect (embed p) q same) (image-kpair p a b old-pair)) pair
          in a , ∣ b , ∣ p , hp , old-pair ∣¬¬ , target-realize (embed a) x (fst equal) ,
            target-realize (embed b) y (snd equal) ∣¬¬ }) rest }) (typed p hp) })
      (subst ⟨_⟩♯ (members F q) hq) })

    backward : ⟨ Result ⟩♯ → ⟨ Codes.Entry x y (embed F) ⟩♯
    backward = rec¬¬ (Codes.Entry x y (embed F))
      (λ { (a , rest) → rec¬¬ (Codes.Entry x y (embed F))
        (λ { (b , entry , ax , by) → subst ⟨_⟩♯
          (cong₂ (λ u v → Codes.Entry u v (embed F))
            (target-reflect (embed a) x ax) (target-reflect (embed b) y by))
          (image-entry a b F entry) }) rest })

  image-relation : (A B F : S) → ⟨ Relation A B F ⟩♯ → ⟨ Targets.Relation (embed A) (embed B) (embed F) ⟩♯
  image-relation A B F typed q hq = rec¬¬ Result
    (λ { (p , hp , same) → map¬¬ (λ { (a , rest) → embed a , map¬¬
      (λ { (b , ha , hb , pair) → embed b , image-member a A ha , image-member b B hb ,
        subst (λ w → ⟨ Codes.KPair w (embed a) (embed b) ⟩♯)
          (target-reflect (embed p) q same) (image-kpair p a b pair) }) rest }) (typed p hp) })
    (subst ⟨_⟩♯ (members F q) hq)
    where
    Result : Ω♯ (ℓ-suc ℓ)
    Result = ∃̄[ x ∶ Model.S ] ∃̄[ y ∶ Model.S ] Model._∈ˢ_ x (embed A)
      ∧̃ (Model._∈ˢ_ y (embed B) ∧̃ Codes.KPair q x y)

  image-function : (A B F : S) → ⟨ Function A B F ⟩♯ → ⟨ Targets.Function (embed A) (embed B) (embed F) ⟩♯
  image-function A B F function = image-relation A B F (fst function) , total , functional
    where
    total : (x : Model.S) → ⟨ Model._∈ˢ_ x (embed A) ⟩♯ → ⟨ ∃̄[ y ∶ Model.S ] Codes.Entry x y (embed F) ⟩♯
    total x hx = rec¬¬ (∃̄[ y ∶ Model.S ] Codes.Entry x y (embed F))
      (λ { (a , ha , same) → map¬¬ (λ { (b , entry) → embed b ,
        subst (λ u → ⟨ Codes.Entry u (embed b) (embed F) ⟩♯) (target-reflect (embed a) x same)
          (image-entry a b F entry) }) (fst (snd function) a ha) })
      (subst ⟨_⟩♯ (members A x) hx)

    functional : ⟨ Targets.Functional (embed F) ⟩♯
    functional x y z (xy , xz) = rec¬¬ (Model._≈ˢ_ y z)
      (λ { (a , rest) → rec¬¬ (Model._≈ˢ_ y z)
        (λ { (b , ab , ax , by) → rec¬¬ (Model._≈ˢ_ y z)
          (λ { (c , rest) → rec¬¬ (Model._≈ˢ_ y z)
            (λ { (d , cd , cx , dz) → target-realize y z
              (sym (target-reflect (embed b) y by) ∙ cong embed (reflect b d
                (snd (snd function) a b d (ab , subst (λ v → ⟨ Entry v d F ⟩♯)
                  (sym (injective a c (target-reflect (embed a) x ax ∙ sym (target-reflect (embed c) x cx)))) cd)))
                ∙ target-reflect (embed d) z dz) }) rest })
          (subst ⟨_⟩♯ (entry-reading A B F (fst function) x z) xz) }) rest })
      (subst ⟨_⟩♯ (entry-reading A B F (fst function) x y) xy)

  image-injection : (A B F : S) → ⟨ Injection A B F ⟩♯ → ⟨ Targets.Injection (embed A) (embed B) (embed F) ⟩♯
  image-injection A B F injection = image-function A B F (fst injection) , injective-values
    where
    typed = fst (fst injection)

    injective-values : ⟨ Targets.Injective (embed F) ⟩♯
    injective-values x y t (xt , yt) = rec¬¬ (Model._≈ˢ_ x y)
      (λ { (a , rest) → rec¬¬ (Model._≈ˢ_ x y)
        (λ { (b , ab , ax , bt) → rec¬¬ (Model._≈ˢ_ x y)
          (λ { (c , rest) → rec¬¬ (Model._≈ˢ_ x y)
            (λ { (d , cd , cy , dt) → target-realize x y
              (sym (target-reflect (embed a) x ax) ∙ cong embed (reflect a c
                (snd injection a c b (ab , subst (λ v → ⟨ Entry c v F ⟩♯)
                  (sym (injective b d (target-reflect (embed b) t bt ∙ sym (target-reflect (embed d) t dt)))) cd)))
                ∙ target-reflect (embed c) y cy) }) rest })
          (subst ⟨_⟩♯ (entry-reading A B F typed y t) yt) }) rest })
      (subst ⟨_⟩♯ (entry-reading A B F typed x t) xt)

  image-cardinal-bound : (A B : S) → ⟨ CardinalLE A B ⟩♯ → ⟨ Targets.CardinalLE (embed A) (embed B) ⟩♯
  image-cardinal-bound A B = map¬¬ (λ { (F , injection) → embed F , image-injection A B F injection })
