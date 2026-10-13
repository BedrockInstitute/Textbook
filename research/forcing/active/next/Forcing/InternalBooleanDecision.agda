{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.InternalBooleanDecision {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.WellOrder 𝒮 using ( subsetAt )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; _≤ᴮ_; ≤ᴮ-refl )
import Forcing.BooleanImplication
import Forcing.InternalBooleanExtension
import Forcing.OrdinaryOperations

open import Forcing.Extraction 𝒮 using ( rec≡; DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithSeparation
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) where

    open Forcing.BooleanImplication 𝒮 extensional B L Cm
    module Extension = Forcing.InternalBooleanExtension.WithSeparation.AtAlgebra
      𝒮 reflect extensional separate B L Cm using ( AdjoinMember; Maximal; MeetBelow; adjoin; adjoin-reading; adjoinAt; decides-maximal; meetBelow-bound; meetBelow-from-bound; module Filters; module OnFilter; module WithLEM )
    open Extension using ( MeetBelow; AdjoinMember; adjoinAt; adjoin; adjoin-reading; Maximal )
    open Extension.Filters using ( IsFilter; Proper; filterFormula; properFormula )

    ComplementOf : S → S → Ω♯ (ℓ-suc ℓ)
    ComplementOf b c = (c ∈ˢ B) ∧̃ (MeetBelow b c (fst ⊥ᴮ) ∧̃
      (∀̃[ t ∶ S ] (t ∈ˢ B) ⇒̃ (MeetBelow b t (fst ⊥ᴮ) ⇒̃ (t ⊆ˢ c))))

    disjointAt : ∀ {n} → Fin n → Fin n → Formula S n
    disjointAt b c = ∀̇∈ (con B)
      (subsetAt zero (suc b) ⇒̇ (subsetAt zero (suc c) ⇒̇
        (∀̇∈ (var zero) (var zero ∈̇ con (fst ⊥ᴮ)))))

    complementAt : ∀ {n} → Fin n → Fin n → Formula S n
    complementAt b c = (var c ∈̇ con B) ∧̇ (disjointAt b c ∧̇
      (∀̇∈ (con B) (disjointAt (suc b) zero ⇒̇ subsetAt zero (suc c))))

    complement-reading : ∀ {n} (b c : Fin n) (γ : Vec S n)
      → (γ ⊨ complementAt b c) ≡ ComplementOf (lookup b γ) (lookup c γ)
    complement-reading b c γ = Ω♯≡ (λ h → h) (λ h → h)

    complement-good : (b : Pt B) → ⟨ ComplementOf (fst b) (fst (¬ᴮ b)) ⟩♯
    complement-good b = snd (¬ᴮ b) , below , greatest
      where
      below : ⟨ MeetBelow (fst b) (fst (¬ᴮ b)) (fst ⊥ᴮ) ⟩♯
      below = Extension.meetBelow-from-bound b (¬ᴮ b) ⊥ᴮ
        (subst (λ u → ⟨ u ≤ᴮ ⊥ᴮ ⟩♯) (sym (¬-∧̃ b)) (≤ᴮ-refl ⊥ᴮ))

      greatest : (t : S) → ⟨ t ∈ˢ B ⟩♯ → ⟨ MeetBelow (fst b) t (fst ⊥ᴮ) ⟩♯
        → ⟨ t ⊆ˢ fst (¬ᴮ b) ⟩♯
      greatest t ht disjoint = ∧̃⊥→≤¬ (t , ht) b
        (∧̃-comm (t , ht) b ∙ ≤⊥→≡⊥ (b ⊓ᴮ (t , ht))
          (Extension.meetBelow-bound b (t , ht) ⊥ᴮ disjoint))

    coded-complement-unique : (b : Pt B) (c : S) → ⟨ ComplementOf (fst b) c ⟩♯ → c ≡ fst (¬ᴮ b)
    coded-complement-unique b c good = cong fst
      (≤ᴮ-antisym {u = c′} {v = ¬ᴮ b}
        (∧̃⊥→≤¬ c′ b (∧̃-comm c′ b ∙ ≤⊥→≡⊥ (b ⊓ᴮ c′)
          (Extension.meetBelow-bound b c′ ⊥ᴮ (fst (snd good)))))
        (snd (snd good) (fst (¬ᴮ b)) (snd (¬ᴮ b)) (fst (snd (complement-good b)))))
      where
      c′ = c , fst good

    Decides : S → Ω♯ (ℓ-suc ℓ)
    Decides F = ∀̃[ b ∶ S ] (b ∈ˢ B) ⇒̃
      (∀̃[ c ∶ S ] ComplementOf b c ⇒̃ ((b ∈ˢ F) ∨̄ (c ∈ˢ F)))

    decidesAt : ∀ {n} → Fin n → Formula S n
    decidesAt F = ∀̇∈ (con B) (∀̇
      (complementAt (suc zero) zero ⇒̇
        ((var (suc zero) ∈̇ var (suc (suc F))) ∨̇ (var zero ∈̇ var (suc (suc F))))))

    decides-reading : ∀ {n} (F : Fin n) (γ : Vec S n)
      → (γ ⊨ decidesAt F) ≡ Decides (lookup F γ)
    decides-reading F γ = Ω♯≡ (λ h → h) (λ h → h)

    IsUltrafilter : S → Ω♯ (ℓ-suc ℓ)
    IsUltrafilter F = IsFilter F ∧̃ (Proper F ∧̃ Decides F)

    ultrafilterFormula : Formula S 1
    ultrafilterFormula = filterFormula ∧̇ (properFormula ∧̇ decidesAt zero)

    ultrafilter-reading : (F : S) → ((F ∷ []) ⊨ ultrafilterFormula) ≡ IsUltrafilter F
    ultrafilter-reading F = Ω♯≡ (λ h → h) (λ h → h)

    ultrafilter-decides : (F : S) → ⟨ IsUltrafilter F ⟩♯
      → (b : Pt B) → ⟨ (fst b ∈ˢ F) ∨̄ (fst (¬ᴮ b) ∈ˢ F) ⟩♯
    ultrafilter-decides F good b = snd (snd good) (fst b) (snd b) (fst (¬ᴮ b)) (complement-good b)

    Adjoined : S → S → S → Ω♯ (ℓ-suc ℓ)
    Adjoined F b G = ∀̃[ p ∶ S ]
      (((p ∈ˢ G) ⇒̃ ((p ∈ˢ B) ∧̃ AdjoinMember F b p)) ∧̃
        (((p ∈ˢ B) ∧̃ AdjoinMember F b p) ⇒̃ (p ∈ˢ G)))

    adjoinedAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
    adjoinedAt F b G = ∀̇
      (((var zero ∈̇ var (suc G)) ⇒̇ ((var zero ∈̇ con B) ∧̇ adjoinAt (suc F) (suc b) zero)) ∧̇
        (((var zero ∈̇ con B) ∧̇ adjoinAt (suc F) (suc b) zero) ⇒̇ (var zero ∈̇ var (suc G))))

    adjoined-reading : ∀ {n} (F b G : Fin n) (γ : Vec S n)
      → (γ ⊨ adjoinedAt F b G) ≡ Adjoined (lookup F γ) (lookup b γ) (lookup G γ)
    adjoined-reading F b G γ = Ω♯≡ (λ h → h) (λ h → h)

    adjoined-self : (F : S) (b : Pt B) → ⟨ Adjoined F (fst b) (adjoin F b) ⟩♯
    adjoined-self F b p = subst ⟨_⟩♯ (adjoin-reading F b p) , subst ⟨_⟩♯ (sym (adjoin-reading F b p))

    adjoined-equality : (F : S) (b : Pt B) (G : S)
      → ⟨ Adjoined F (fst b) G ⟩♯ → G ≡ adjoin F b
    adjoined-equality F b G good = extensional (λ p → Ω♯≡
      (λ hp → subst ⟨_⟩♯ (sym (adjoin-reading F b p)) (fst (good p) hp))
      (λ hp → snd (good p) (subst ⟨_⟩♯ (adjoin-reading F b p) hp)))

    Next : S → S → S → Ω♯ (ℓ-suc ℓ)
    Next F b G = ∃̄[ c ∶ S ] ComplementOf b c ∧̃
      (((c ∈ˢ F) ∧̃ (G ≈ˢ F)) ∨̄ (((c ∈ˢ F) ⇒̃ ⊥̃) ∧̃ Adjoined F b G))

    nextFormula : Formula S 3
    nextFormula = ∃̇ (complementAt (suc (suc zero)) zero ∧̇
      (((var zero ∈̇ var (suc (suc (suc zero)))) ∧̇
          (var (suc zero) ≐ var (suc (suc (suc zero))))) ∨̇
        ((¬̇ (var zero ∈̇ var (suc (suc (suc zero))))) ∧̇
          adjoinedAt (suc (suc (suc zero))) (suc (suc zero)) (suc zero))))

    next-reading : (F b G : S) → ((G ∷ b ∷ F ∷ []) ⊨ nextFormula) ≡ Next F b G
    next-reading F b G = Ω♯≡ (λ h → h) (λ h → h)

    module WithLEM where

      maximal-ultrafilter : (F : S) → Maximal F ≡ IsUltrafilter F
      maximal-ultrafilter F = Ω♯≡
        (λ maximal → fst maximal , fst (snd maximal) ,
          (λ b hb c complement → subst
            (λ t → ⟨ (b ∈ˢ F) ∨̄ (t ∈ˢ F) ⟩♯)
            (sym (coded-complement-unique (b , hb) c complement))
            (Extension.WithLEM.maximal-decides F maximal (b , hb))))
        (λ good → Extension.decides-maximal F (fst good) (fst (snd good)) (ultrafilter-decides F good))

      next-exists : (F : S) (b : Pt B) → ⟨ ∃̄[ G ∶ S ] Next F (fst b) G ⟩♯
      next-exists F b = byCases (fst (¬ᴮ b) ∈ˢ F) (∃̄[ G ∶ S ] Next F (fst b) G)
        (λ member → ∣ F , ∣ fst (¬ᴮ b) , complement-good b , ∣ inl (member , realize F F refl) ∣¬¬ ∣¬¬ ∣¬¬)
        λ absent → ∣ adjoin F b , ∣ fst (¬ᴮ b) , complement-good b , ∣ inr (absent , adjoined-self F b) ∣¬¬ ∣¬¬ ∣¬¬

    Branch : S → S → S → S → Ω♯ (ℓ-suc ℓ)
    Branch F b c G = ((c ∈ˢ F) ∧̃ (G ≈ˢ F)) ∨̄ (((c ∈ˢ F) ⇒̃ ⊥̃) ∧̃ Adjoined F b G)

    next-unique : (F : S) (b : Pt B) (G H : S)
      → ⟨ Next F (fst b) G ⟩♯ → ⟨ Next F (fst b) H ⟩♯ → G ≡ H
    next-unique F b G H nextG nextH = rec≡ reflect realize
      (λ { (c , cc , branchG) → rec≡ reflect realize
        (λ { (d , cd , branchH) → compare c d (coded-complement-unique b c cc ∙ sym (coded-complement-unique b d cd))
          branchG branchH }) nextH }) nextG
      where
      compare : (c d : S) → c ≡ d → ⟨ Branch F (fst b) c G ⟩♯ → ⟨ Branch F (fst b) d H ⟩♯ → G ≡ H
      compare c d cd branchG branchH = rec≡ reflect realize
        (λ { (inl (hc , same)) → rec≡ reflect realize
               (λ { (inl (hd , same′)) → reflect G F same ∙ sym (reflect H F same′)
                  ; (inr (nd , adjoined)) → ⊥*-rec (nd (subst (λ t → ⟨ t ∈ˢ F ⟩♯) cd hc)) }) branchH
           ; (inr (nc , adjoined)) → rec≡ reflect realize
               (λ { (inl (hd , same′)) → ⊥*-rec (nc (subst (λ t → ⟨ t ∈ˢ F ⟩♯) (sym cd) hd))
                  ; (inr (nd , adjoined′)) → adjoined-equality F b G adjoined
                    ∙ sym (adjoined-equality F b H adjoined′) }) branchH }) branchG

    StepGood : S → Pt B → S → Ω♯ (ℓ-suc ℓ)
    StepGood F b G = IsFilter G ∧̃ (Proper G ∧̃ ((F ⊆ˢ G) ∧̃
      ((fst b ∈ˢ G) ∨̄ (fst (¬ᴮ b) ∈ˢ G))))

    next-good : (F : S) → ⟨ IsFilter F ⟩♯ → ⟨ Proper F ⟩♯
      → (b : Pt B) (G : S) → ⟨ Next F (fst b) G ⟩♯ → ⟨ StepGood F b G ⟩♯
    next-good F filter proper b G next = rec¬¬ (StepGood F b G)
      (λ { (c , cc , branch) → rec¬¬ (StepGood F b G)
        (λ { (inl (hc , same)) → subst (λ H → ⟨ StepGood F b H ⟩♯) (sym (reflect G F same))
               (filter , proper , (λ p hp → hp) ,
                 ∣ inr (subst (λ t → ⟨ t ∈ˢ F ⟩♯) (coded-complement-unique b c cc) hc) ∣¬¬)
           ; (inr (nc , adjoined)) → subst (λ H → ⟨ StepGood F b H ⟩♯) (sym (adjoined-equality F b G adjoined))
               (Generated.adjoin-filter b ,
                 subst ⟨_⟩♯ (sym (Generated.adjoin-proper b))
                   (λ h → nc (subst (λ t → ⟨ t ∈ˢ F ⟩♯) (sym (coded-complement-unique b c cc)) h)) ,
                 Generated.adjoin-contains b , ∣ inl (Generated.adjoin-generator b) ∣¬¬) }) branch }) next
      where
      module Generated = Extension.OnFilter F filter using ( adjoin-contains; adjoin-filter; adjoin-generator; adjoin-proper )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasSeparation )
  open WithSeparation (OrdinaryZFC.equality-reflects model)
    (OrdinaryZFC.equality-realizes model) Sets.extensional Sets.hasSeparation public
