{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.GroundTransfer {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth; stableUniform; module Pullback )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Hyperdoctrine using ( Hyperdoctrine; Morphism; wkₜ )
open import FOL.Syntax using ( Formula; Term; con; var )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import FOL.Semantics
import Forcing.GroundEmbedding
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ¬¬♯; rec¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

private
  empty : ⊥₀ → S
  empty ()

module Source = At ⊥₀ empty using ( _⊨_ )

module Embedded (𝒯 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) {ℓK} {K : Type ℓK}
  (ι : K → S) (ιᵀ : K → ZFStructure.S 𝒯) (g : S → ZFStructure.S 𝒯) (g-con : (c : K) → g (ι c) ≡ ιᵀ c)
  (g-∈ : (x y : S) → ZFStructure._∈ˢ_ 𝒯 (g x) (g y) ≡ (x ∈ˢ y))
  (g-≈ : (x y : S) → ZFStructure._≈ˢ_ 𝒯 (g x) (g y) ≡ (x ≈ˢ y))
  (members : (a : S) (v : ZFStructure.S 𝒯) → ⟨ ZFStructure._∈ˢ_ 𝒯 v (g a) ⟩♯ → ⟨ ¬¬♯ (Σ[ c ∶ S ] g c ≡ v) ⟩♯) where

  private
    module P = Pullback {K = K} 𝒮 𝒯 (stableTruth S) (stableTruth (ZFStructure.S 𝒯)) (stableUniform S (ZFStructure.S 𝒯)) ι ιᵀ
    module Hs = P.Sem₁
    module Ht = P.Sem₂
    module Ds = Hyperdoctrine Hs.hyperdoctrine
    module Dt = Hyperdoctrine Ht.hyperdoctrine
    module As = FOL.Semantics.Agree 𝒮 (stableTruth (ZFStructure.S 𝒮)) K ι using ( agree; look )
    module At′ = FOL.Semantics.Agree 𝒯 (stableTruth (ZFStructure.S 𝒯)) K ιᵀ using ( agree; look )
    open Morphism (P.Along.morphism g g-con g-∈ g-≈) using ( Obligation; preservation )

    gs : ∀ {n} → Hs.Env n → Ht.Env n
    gs ρ i = g (ρ i)

    cons-g : ∀ {n} (x : S) (ρ : Hs.Env n) → gs (Hs.cons x ρ) ≡ Ht.cons (g x) (gs ρ)
    cons-g x ρ = funExt λ { zero → refl ; (suc i) → refl }

    term-g : ∀ {n} (t : Term K n) (ρ : Hs.Env n) → Ht.⟦ t ⟧ₜ (gs ρ) ≡ g (Hs.⟦ t ⟧ₜ ρ)
    term-g (con c) ρ = sym (g-con c)
    term-g (var i) ρ = refl

    wk-ev : ∀ {n} (t : Term K n) (v : ZFStructure.S 𝒯) (ρ : Ht.Env n) → Ht.⟦ wkₜ t ⟧ₜ (Ht.cons v ρ) ≡ Ht.⟦ t ⟧ₜ ρ
    wk-ev (con c) v ρ = refl
    wk-ev (var i) v ρ = refl

    inside : ∀ {n} (t : Term K n) (ρ : Hs.Env n) (v : ZFStructure.S 𝒯)
      → ⟨ ZFStructure._∈ˢ_ 𝒯 v (Ht.⟦ wkₜ t ⟧ₜ (Ht.cons v (gs ρ))) ⟩♯ → ⟨ ¬¬♯ (Σ[ c ∶ S ] g c ≡ v) ⟩♯
    inside t ρ v hv = members (Hs.⟦ t ⟧ₜ ρ) v
      (subst (λ s → ⟨ ZFStructure._∈ˢ_ 𝒯 v s ⟩♯) (wk-ev t v (gs ρ) ∙ term-g t ρ) hv)

    moved : ∀ {n} (ρ : Hs.Env n) (c : S) (v : ZFStructure.S 𝒯) → g c ≡ v → gs (Hs.cons c ρ) ≡ Ht.cons v (gs ρ)
    moved ρ c v e = cons-g c ρ ∙ cong (λ w → Ht.cons w (gs ρ)) e

    obligation : ∀ {n} {φ : Formula K n} → Δ₀ φ → Obligation φ
    obligation δ-∈ = tt*
    obligation δ-≐ = tt*
    obligation (δ-∧ d e) = obligation d , obligation e
    obligation (δ-∨ d e) = obligation d , obligation e
    obligation (δ-⇒ d e) = obligation d , obligation e
    obligation δ-⊥ = tt*
    obligation (δ-∀∈ {t = t} {φ = φ} d) = obligation d , funExt λ ρ → Ω♯≡ (fwd ρ) (bwd ρ)
      where
      B : Dt.Pred _
      B = Dt.bound t Dt.⇒ Dt.⟦ φ ⟧
      fwd : (ρ : Hs.Env _) → ⟨ Dt.∀[ B ] (gs ρ) ⟩♯ → ⟨ Ds.∀[ (λ σ → B (gs σ)) ] ρ ⟩♯
      fwd ρ h x = subst (λ r → ⟨ B r ⟩♯) (sym (cons-g x ρ)) (h (g x))
      bwd : (ρ : Hs.Env _) → ⟨ Ds.∀[ (λ σ → B (gs σ)) ] ρ ⟩♯ → ⟨ Dt.∀[ B ] (gs ρ) ⟩♯
      bwd ρ h v hv = rec¬¬ (Dt.⟦ φ ⟧ (Ht.cons v (gs ρ)))
        (λ { (c , e) → subst (λ r → ⟨ B r ⟩♯) (moved ρ c v e) (h c) hv }) (inside t ρ v hv)
    obligation (δ-∃∈ {t = t} {φ = φ} d) = obligation d , funExt λ ρ → Ω♯≡ (fwd ρ) (bwd ρ)
      where
      C : Dt.Pred _
      C = Dt.bound t Dt.∧ Dt.⟦ φ ⟧
      fwd : (ρ : Hs.Env _) → ⟨ Dt.∃[ C ] (gs ρ) ⟩♯ → ⟨ Ds.∃[ (λ σ → C (gs σ)) ] ρ ⟩♯
      fwd ρ = rec¬¬ (Ds.∃[ (λ σ → C (gs σ)) ] ρ) λ { (v , w) → map¬¬
        (λ { (c , e) → c , subst (λ r → ⟨ C r ⟩♯) (sym (moved ρ c v e)) w }) (inside t ρ v (fst w)) }
      bwd : (ρ : Hs.Env _) → ⟨ Ds.∃[ (λ σ → C (gs σ)) ] ρ ⟩♯ → ⟨ Dt.∃[ C ] (gs ρ) ⟩♯
      bwd ρ = map¬¬ λ { (x , w) → g x , subst (λ r → ⟨ C r ⟩♯) (cons-g x ρ) w }

    look-g : ∀ {n} (η : Vec S n) → At′.look (map g η) ≡ gs (As.look η)
    look-g η = funExt λ i → go i η
      where
      go : ∀ {n} (i : Fin n) (η : Vec S n) → lookup i (map g η) ≡ g (lookup i η)
      go zero (x ∷ η) = refl
      go (suc i) (x ∷ η) = go i η

  opaque
    transfer : ∀ {n} (φ : Formula K n) → Δ₀ φ → (η : Vec S n)
      → FOL.Semantics.At._⊨_ 𝒯 (stableTruth (ZFStructure.S 𝒯)) K ιᵀ (map g η) φ ≡ At._⊨_ K ι η φ
    transfer φ d η = sym (At′.agree φ (map g η)) ∙ cong Dt.⟦ φ ⟧ (look-g η)
      ∙ cong (λ h → h (As.look η)) (preservation Δ₀ obligation d) ∙ As.agree φ η

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Embeddings = Forcing.GroundEmbedding.FromZFC 𝒮 model describes using ( module AtGeneric )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    module Embedding = Embeddings.AtGeneric B R z order U generic using ( module AtBase; module Extension )
    module Truth = Embedding.Extension using ( module WithConstants; module WithChoice; describesQ; ValidName; Carrier; value; structure; extensional; representative; membership )

    private
      emptyName : ⊥₀ → Truth.ValidName
      emptyName ()

    module Target = FOL.Semantics.At Truth.structure (stableTruth _) ⊥₀ (λ c → Truth.value (emptyName c)) using ( _⊨_ )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      module Ground = Embedding.AtBase b hb using ( embed; checkName; value-reading; membership-reading; injective; ground-membership; image-kpair; image-entry; omega-natural )
      open Ground using ( embed )

      private
        equality : (x y : S) → ZFStructure._≈ˢ_ Truth.structure (embed x) (embed y) ≡ (x ≈ˢ y)
        equality x y = Ω♯≡ (λ e → equality-realizes x y (Ground.injective x y e))
          (λ e → cong embed (equality-reflects x y e))

        members : (a : S) (v : Truth.Carrier) → ⟨ Truth.membership v (embed a) ⟩♯ → ⟨ ¬¬♯ (Σ[ c ∶ S ] embed c ≡ v) ⟩♯
        members a v hv = map¬¬ (λ { (c , _ , e) → c , e }) (subst ⟨_⟩♯ (Ground.membership-reading a v) hv)

        module Absolute = Embedded Truth.structure empty (λ c → Truth.value (emptyName c)) embed (λ ())
          Ground.ground-membership equality members using ( transfer )

      transfer : ∀ {n} (φ : Formula ⊥₀ n) → Δ₀ φ → (η : Vec S n)
        → Target._⊨_ (map embed η) φ ≡ Source._⊨_ η φ
      transfer = Absolute.transfer
