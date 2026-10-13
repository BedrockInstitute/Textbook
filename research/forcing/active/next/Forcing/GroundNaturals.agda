{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GroundNaturals {ℓ} (𝒮 𝒩 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( con; var; _∈̇_; ¬̇_ )
open import FOL.ZFModel 𝒩 stableTruth using ( ℩; ℩-spec )
open import Forcing.Infinity 𝒮 using ( Empty; Successor )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
import Forcing.AxiomSyntax
import Forcing.OrdinaryTheory
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.Infinity
import Forcing.Extraction
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
private module Model = ZFStructure 𝒩 using ( S; _∈ˢ_; _≈ˢ_ )
private module TargetTheory = Forcing.OrdinaryTheory 𝒩 using ( ModelsZF; OrdinaryZFC; module OrdinaryZFC )
private module TargetInfinity = Forcing.Infinity 𝒩 using ( Empty; Inductive; Successor )
private module TargetNaturals = Forcing.OrdinaryNaturals 𝒩 using ( NaturalNumbers )
private module TargetExtraction = Forcing.Extraction 𝒩 using ( DefinableDescription )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription)
  (target-reflect : (x y : Model.S) → ⟨ Model._≈ˢ_ x y ⟩♯ → x ≡ y)
  (target-realize : (x y : Model.S) → x ≡ y → ⟨ Model._≈ˢ_ x y ⟩♯)
  (target-models : TargetTheory.ModelsZF) (target-sheaf : TargetExtraction.DefinableDescription)
  (ω : S) (hω : ⟨ Forcing.OrdinaryNaturals.NaturalNumbers 𝒮 ω ⟩♯)
  (embed : S → Model.S)
  (members : (a : S) (y : Model.S) → Model._∈ˢ_ y (embed a)
    ≡ (∃̄[ c ∶ S ] (c ∈ˢ a) ∧̃ Model._≈ˢ_ (embed c) y)) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( inductive-successor; inductive-zero; natural-unique; omega-natural; successor; successor-law; zero-empty; zero-or-successor; zero-set; ω )
  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒩 target-reflect target-models target-sheaf using ( hasFoundation; hasSeparation; hasReplacement )
  private module Numbers = Forcing.OrdinaryNaturals.FromTheory 𝒩 target-reflect target-realize target-models target-sheaf using ( empty-unique; inductive-successor; inductive-zero; successor-unique )

  private
    old-step : (a : S) → ⟨ a ∈ˢ ω ⟩♯
      → ⟨ Empty a ∨̄ (∃̄[ c ∶ S ] (c ∈ˢ ω) ∧̃ Successor c a) ⟩♯
    old-step a ha = rec¬¬ (Empty a ∨̄ (∃̄[ c ∶ S ] (c ∈ˢ ω) ∧̃ Successor c a))
      (λ { (inl empty) → ∣ inl empty ∣¬¬
         ; (inr rest) → ∣ inr (map¬¬ (λ { (c , hc , successor) → c ,
             subst (λ W → ⟨ c ∈ˢ W ⟩♯) (sym equal) hc , successor }) rest) ∣¬¬ })
      (Naturals.zero-or-successor a (subst (λ W → ⟨ a ∈ˢ W ⟩♯) equal ha))
      where
      equal : ω ≡ Naturals.ω
      equal = Naturals.natural-unique ω Naturals.ω hω Naturals.omega-natural

    member-in : (a c : S) → ⟨ c ∈ˢ a ⟩♯ → ⟨ Model._∈ˢ_ (embed c) (embed a) ⟩♯
    member-in a c hc = subst ⟨_⟩♯ (sym (members a (embed c)))
      ∣ c , hc , target-realize (embed c) (embed c) refl ∣¬¬

  image-empty : (a : S) → ⟨ Empty a ⟩♯ → ⟨ TargetInfinity.Empty (embed a) ⟩♯
  image-empty a empty y hy = rec¬¬ ⊥̃
    (λ { (c , hc , equal) → ⊥*-rec (empty c hc) }) (subst ⟨_⟩♯ (members a y) hy)

  image-successor : (a s : S) → ⟨ Successor a s ⟩♯ → ⟨ TargetInfinity.Successor (embed a) (embed s) ⟩♯
  image-successor a s successor y = forward , backward
    where
    forward : ⟨ Model._∈ˢ_ y (embed s) ⟩♯
      → ⟨ Model._∈ˢ_ y (embed a) ∨̄ Model._≈ˢ_ y (embed a) ⟩♯
    forward hy = rec¬¬ (Model._∈ˢ_ y (embed a) ∨̄ Model._≈ˢ_ y (embed a))
      (λ { (c , hc , equal) → rec¬¬ (Model._∈ˢ_ y (embed a) ∨̄ Model._≈ˢ_ y (embed a))
        (λ { (inl member) → ∣ inl (subst (λ v → ⟨ Model._∈ˢ_ v (embed a) ⟩♯)
                 (target-reflect (embed c) y equal) (member-in a c member)) ∣¬¬
           ; (inr same) → ∣ inr (target-realize y (embed a)
                 (sym (target-reflect (embed c) y equal) ∙ cong embed (reflect c a same))) ∣¬¬ })
        (fst (successor c) hc) }) (subst ⟨_⟩♯ (members s y) hy)

    backward : ⟨ Model._∈ˢ_ y (embed a) ∨̄ Model._≈ˢ_ y (embed a) ⟩♯
      → ⟨ Model._∈ˢ_ y (embed s) ⟩♯
    backward = rec¬¬ (Model._∈ˢ_ y (embed s))
      (λ { (inl member) → subst ⟨_⟩♯ (sym (members s y))
               (map¬¬ (λ { (c , hc , equal) → c , snd (successor c) ∣ inl hc ∣¬¬ , equal })
                 (subst ⟨_⟩♯ (members a y) member))
         ; (inr equal) → subst (λ v → ⟨ Model._∈ˢ_ v (embed s) ⟩♯)
             (sym (target-reflect y (embed a) equal))
             (member-in s a (snd (successor a) ∣ inr (realize a a refl) ∣¬¬)) })

  image-inductive : ⟨ TargetInfinity.Inductive (embed ω) ⟩♯
  image-inductive = ∣ embed Naturals.zero-set , member-in ω Naturals.zero-set (Naturals.inductive-zero ω (fst hω)) ,
      image-empty Naturals.zero-set Naturals.zero-empty ∣¬¬ ,
    λ x hx → map¬¬ (λ { (a , ha , equal) → embed (Naturals.successor a) ,
      member-in ω (Naturals.successor a) (Naturals.inductive-successor ω (fst hω) a ha) ,
      subst (λ v → ⟨ TargetInfinity.Successor v (embed (Naturals.successor a)) ⟩♯)
        (target-reflect (embed a) x equal) (image-successor a (Naturals.successor a) (Naturals.successor-law a)) })
      (subst ⟨_⟩♯ (members ω x) hx)

  image-natural : ⟨ TargetNaturals.NaturalNumbers (embed ω) ⟩♯
  image-natural = image-inductive , least
    where
    least : (J : Model.S) → ⟨ TargetInfinity.Inductive J ⟩♯
      → (v : Model.S) → ⟨ Model._∈ˢ_ v (embed ω) ⟩♯ → ⟨ Model._∈ˢ_ v J ⟩♯
    least J hJ v hv = byCases (Model._∈ˢ_ v J) (Model._∈ˢ_ v J) (λ member → member)
      λ absent → rec¬¬ (Model._∈ˢ_ v J)
      (λ { (x , hx , minimal) → rec¬¬ (Model._∈ˢ_ v J)
        (λ { (a , ha , equal) → ⊥*-rec
          (snd (subst ⟨_⟩♯ (reading (embed a))
            (subst (λ y → ⟨ Model._∈ˢ_ y D ⟩♯) (sym (target-reflect (embed a) x equal)) hx))
            (inJ a ha x equal minimal)) })
        (subst ⟨_⟩♯ (members ω x) (fst (subst ⟨_⟩♯ (reading x) hx))) })
      (Sets.hasFoundation D ∣ v , subst ⟨_⟩♯ (sym (reading v)) (hv , absent) ∣¬¬)
      where
      supplier = Sets.hasSeparation (embed ω) (¬̇ (var zero ∈̇ con J))
      D = ℩ supplier

      reading : (x : Model.S) → Model._∈ˢ_ x D
        ≡ (Model._∈ˢ_ x (embed ω) ∧̃ (Model._∈ˢ_ x J ⇒̃ ⊥̃))
      reading x = ℩-spec supplier x

      inJ : (a : S) → ⟨ a ∈ˢ ω ⟩♯ → (x : Model.S) → ⟨ Model._≈ˢ_ (embed a) x ⟩♯
        → ((y : Model.S) → ⟨ Model._∈ˢ_ y D ⟩♯ → ⟨ Model._∈ˢ_ y x ⇒̃ ⊥̃ ⟩♯)
        → ⟨ Model._∈ˢ_ (embed a) J ⟩♯
      inJ a ha x equal minimal = rec¬¬ (Model._∈ˢ_ (embed a) J)
        (λ { (inl empty) → subst (λ y → ⟨ Model._∈ˢ_ y J ⟩♯)
                 (sym (Numbers.empty-unique (embed a) (image-empty a empty)))
                 (Numbers.inductive-zero J hJ)
           ; (inr rest) → rec¬¬ (Model._∈ˢ_ (embed a) J)
               (λ { (c , hc , successor) → subst (λ y → ⟨ Model._∈ˢ_ y J ⟩♯)
                 (sym (Numbers.successor-unique (embed c) (embed a) (image-successor c a successor)))
                 (Numbers.inductive-successor J hJ (embed c) (predecessorJ c hc successor)) }) rest })
        (old-step a ha)
        where
        predecessorJ : (c : S) → ⟨ c ∈ˢ ω ⟩♯ → ⟨ Successor c a ⟩♯ → ⟨ Model._∈ˢ_ (embed c) J ⟩♯
        predecessorJ c hc successor = byCases (Model._∈ˢ_ (embed c) J) (Model._∈ˢ_ (embed c) J) (λ member → member)
          λ absent → ⊥*-rec (minimal (embed c)
          (subst ⟨_⟩♯ (sym (reading (embed c)))
            (member-in ω c hc , absent))
          (subst (λ y → ⟨ Model._∈ˢ_ (embed c) y ⟩♯) (target-reflect (embed a) x equal)
            (member-in a c (snd (successor c) ∣ inr (realize c c refl) ∣¬¬))))

module FromZFC (ground : OrdinaryZFC) (describes : DefinableDescription)
  (extension : TargetTheory.OrdinaryZFC) (target-sheaf : TargetExtraction.DefinableDescription)
  (ω : S) (hω : ⟨ Forcing.OrdinaryNaturals.NaturalNumbers 𝒮 ω ⟩♯)
  (embed : S → Model.S)
  (members : (a : S) (y : Model.S) → Model._∈ˢ_ y (embed a)
    ≡ (∃̄[ c ∶ S ] (c ∈ˢ a) ∧̃ Model._≈ˢ_ (embed c) y)) where

  open FromTheory (OrdinaryZFC.equality-reflects ground) (OrdinaryZFC.equality-realizes ground)
    (λ axiom → OrdinaryZFC.axioms ground (Forcing.AxiomSyntax.zf axiom)) describes
    (TargetTheory.OrdinaryZFC.equality-reflects extension) (TargetTheory.OrdinaryZFC.equality-realizes extension)
    (λ axiom → TargetTheory.OrdinaryZFC.axioms extension (Forcing.AxiomSyntax.zf axiom)) target-sheaf ω hω embed members public
