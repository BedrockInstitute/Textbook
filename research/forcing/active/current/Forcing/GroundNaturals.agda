{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.GroundNaturals {ℓ} (𝒮 𝒩 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( con; var; _∈̇_; ¬̇_ )
open import FOL.ZFModel 𝒩 using ( ℩; ℩-spec )
open import Forcing.Infinity 𝒮 using ( Empty; Successor )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
import Forcing.AxiomSyntax
import Forcing.OrdinaryTheory
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.Infinity

open hPropView 𝒮
private module Model = hPropView 𝒩 using ( S; _∈ˢ_; _≈ˢ_ )
private module TargetTheory = Forcing.OrdinaryTheory 𝒩 using ( ModelsZF; OrdinaryZFC; module OrdinaryZFC )
private module TargetInfinity = Forcing.Infinity 𝒩 using ( Empty; Inductive; Successor )
private module TargetNaturals = Forcing.OrdinaryNaturals 𝒩 using ( NaturalNumbers )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF)
  (target-reflect : (x y : Model.S) → ⟨ Model._≈ˢ_ x y ⟩ → x ≡ y)
  (target-realize : (x y : Model.S) → x ≡ y → ⟨ Model._≈ˢ_ x y ⟩)
  (target-models : TargetTheory.ModelsZF) (lem : LEM ℓ)
  (ω : S) (hω : ⟨ Forcing.OrdinaryNaturals.NaturalNumbers 𝒮 ω ⟩)
  (embed : S → Model.S)
  (members : (a : S) (y : Model.S) → Model._∈ˢ_ y (embed a)
    ≡ (∃[ c ∶ S ] (c ∈ˢ a) ⊓ Model._≈ˢ_ (embed c) y)) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models using ( inductive-successor; inductive-zero; natural-unique; omega-natural; successor; successor-law; zero-empty; zero-or-successor; zero-set; ω )
  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒩 target-reflect target-models using ( hasFoundation; hasSeparation; hasReplacement )
  private module Numbers = Forcing.OrdinaryNaturals.FromTheory 𝒩 target-reflect target-realize target-models using ( empty-unique; inductive-successor; inductive-zero; successor-unique )

  private
    old-step : (a : S) → ⟨ a ∈ˢ ω ⟩
      → ⟨ Empty a ⊔ (∃[ c ∶ S ] (c ∈ˢ ω) ⊓ Successor c a) ⟩
    old-step a ha = rec₁ ⟨ Empty a ⊔ (∃[ c ∶ S ] (c ∈ˢ ω) ⊓ Successor c a) ⟩isProp
      (λ { (inl empty) → ∣ inl empty ∣₁
         ; (inr rest) → ∣ inr (map₁ (λ { (c , hc , successor) → c ,
             subst (λ W → ⟨ c ∈ˢ W ⟩) (sym equal) hc , successor }) rest) ∣₁ })
      (Naturals.zero-or-successor a (subst (λ W → ⟨ a ∈ˢ W ⟩) equal ha))
      where
      equal : ω ≡ Naturals.ω
      equal = Naturals.natural-unique ω Naturals.ω hω Naturals.omega-natural

    member-in : (a c : S) → ⟨ c ∈ˢ a ⟩ → ⟨ Model._∈ˢ_ (embed c) (embed a) ⟩
    member-in a c hc = subst ⟨_⟩ (sym (members a (embed c)))
      ∣ c , hc , target-realize (embed c) (embed c) refl ∣₁

  image-empty : (a : S) → ⟨ Empty a ⟩ → ⟨ TargetInfinity.Empty (embed a) ⟩
  image-empty a empty y hy = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
    (λ { (c , hc , equal) → ⊥*-rec (empty c hc) }) (subst ⟨_⟩ (members a y) hy)

  image-successor : (a s : S) → ⟨ Successor a s ⟩ → ⟨ TargetInfinity.Successor (embed a) (embed s) ⟩
  image-successor a s successor y = forward , backward
    where
    forward : ⟨ Model._∈ˢ_ y (embed s) ⟩
      → ⟨ Model._∈ˢ_ y (embed a) ⊔ Model._≈ˢ_ y (embed a) ⟩
    forward hy = rec₁ ⟨ Model._∈ˢ_ y (embed a) ⊔ Model._≈ˢ_ y (embed a) ⟩isProp
      (λ { (c , hc , equal) → rec₁ ⟨ Model._∈ˢ_ y (embed a) ⊔ Model._≈ˢ_ y (embed a) ⟩isProp
        (λ { (inl member) → ∣ inl (subst (λ v → ⟨ Model._∈ˢ_ v (embed a) ⟩)
                 (target-reflect (embed c) y equal) (member-in a c member)) ∣₁
           ; (inr same) → ∣ inr (target-realize y (embed a)
                 (sym (target-reflect (embed c) y equal) ∙ cong embed (reflect c a same))) ∣₁ })
        (fst (successor c) hc) }) (subst ⟨_⟩ (members s y) hy)

    backward : ⟨ Model._∈ˢ_ y (embed a) ⊔ Model._≈ˢ_ y (embed a) ⟩
      → ⟨ Model._∈ˢ_ y (embed s) ⟩
    backward = rec₁ ⟨ Model._∈ˢ_ y (embed s) ⟩isProp
      (λ { (inl member) → subst ⟨_⟩ (sym (members s y))
               (map₁ (λ { (c , hc , equal) → c , snd (successor c) ∣ inl hc ∣₁ , equal })
                 (subst ⟨_⟩ (members a y) member))
         ; (inr equal) → subst (λ v → ⟨ Model._∈ˢ_ v (embed s) ⟩)
             (sym (target-reflect y (embed a) equal))
             (member-in s a (snd (successor a) ∣ inr (realize a a refl) ∣₁)) })

  image-inductive : ⟨ TargetInfinity.Inductive (embed ω) ⟩
  image-inductive = ∣ embed Naturals.zero-set , member-in ω Naturals.zero-set (Naturals.inductive-zero ω (fst hω)) ,
      image-empty Naturals.zero-set Naturals.zero-empty ∣₁ ,
    λ x hx → map₁ (λ { (a , ha , equal) → embed (Naturals.successor a) ,
      member-in ω (Naturals.successor a) (Naturals.inductive-successor ω (fst hω) a ha) ,
      subst (λ v → ⟨ TargetInfinity.Successor v (embed (Naturals.successor a)) ⟩)
        (target-reflect (embed a) x equal) (image-successor a (Naturals.successor a) (Naturals.successor-law a)) })
      (subst ⟨_⟩ (members ω x) hx)

  image-natural : ⟨ TargetNaturals.NaturalNumbers (embed ω) ⟩
  image-natural = image-inductive , least
    where
    least : (J : Model.S) → ⟨ TargetInfinity.Inductive J ⟩
      → (v : Model.S) → ⟨ Model._∈ˢ_ v (embed ω) ⟩ → ⟨ Model._∈ˢ_ v J ⟩
    least J hJ v hv with lem (Model._∈ˢ_ v J)
    ... | yes member = member
    ... | no absent = rec₁ ⟨ Model._∈ˢ_ v J ⟩isProp
      (λ { (x , hx , minimal) → rec₁ ⟨ Model._∈ˢ_ v J ⟩isProp
        (λ { (a , ha , equal) → ⊥*-rec
          (snd (subst ⟨_⟩ (reading (embed a))
            (subst (λ y → ⟨ Model._∈ˢ_ y D ⟩) (sym (target-reflect (embed a) x equal)) hx))
            (inJ a ha x equal minimal)) })
        (subst ⟨_⟩ (members ω x) (fst (subst ⟨_⟩ (reading x) hx))) })
      (Sets.hasFoundation D ∣ v , subst ⟨_⟩ (sym (reading v)) (hv , λ member → ⊥₀-rec (absent member)) ∣₁)
      where
      supplier = Sets.hasSeparation (embed ω) (¬̇ (var zero ∈̇ con J))
      D = ℩ supplier

      reading : (x : Model.S) → Model._∈ˢ_ x D
        ≡ (Model._∈ˢ_ x (embed ω) ⊓ (Model._∈ˢ_ x J ⇒ ⊥ {ℓ}))
      reading x = ℩-spec supplier x

      inJ : (a : S) → ⟨ a ∈ˢ ω ⟩ → (x : Model.S) → ⟨ Model._≈ˢ_ (embed a) x ⟩
        → ((y : Model.S) → ⟨ Model._∈ˢ_ y D ⟩ → ⟨ Model._∈ˢ_ y x ⇒ ⊥ {ℓ} ⟩)
        → ⟨ Model._∈ˢ_ (embed a) J ⟩
      inJ a ha x equal minimal = rec₁ ⟨ Model._∈ˢ_ (embed a) J ⟩isProp
        (λ { (inl empty) → subst (λ y → ⟨ Model._∈ˢ_ y J ⟩)
                 (sym (Numbers.empty-unique (embed a) (image-empty a empty)))
                 (Numbers.inductive-zero J hJ)
           ; (inr rest) → rec₁ ⟨ Model._∈ˢ_ (embed a) J ⟩isProp
               (λ { (c , hc , successor) → subst (λ y → ⟨ Model._∈ˢ_ y J ⟩)
                 (sym (Numbers.successor-unique (embed c) (embed a) (image-successor c a successor)))
                 (Numbers.inductive-successor J hJ (embed c) (predecessorJ c hc successor)) }) rest })
        (old-step a ha)
        where
        predecessorJ : (c : S) → ⟨ c ∈ˢ ω ⟩ → ⟨ Successor c a ⟩ → ⟨ Model._∈ˢ_ (embed c) J ⟩
        predecessorJ c hc successor with lem (Model._∈ˢ_ (embed c) J)
        ... | yes member = member
        ... | no absent = ⊥*-rec (minimal (embed c)
          (subst ⟨_⟩ (sym (reading (embed c)))
            (member-in ω c hc , λ member → ⊥₀-rec (absent member)))
          (subst (λ y → ⟨ Model._∈ˢ_ (embed c) y ⟩) (target-reflect (embed a) x equal)
            (member-in a c (snd (successor c) ∣ inr (realize c c refl) ∣₁))))

module FromZFC (ground : OrdinaryZFC) (extension : TargetTheory.OrdinaryZFC) (lem : LEM ℓ)
  (ω : S) (hω : ⟨ Forcing.OrdinaryNaturals.NaturalNumbers 𝒮 ω ⟩)
  (embed : S → Model.S)
  (members : (a : S) (y : Model.S) → Model._∈ˢ_ y (embed a)
    ≡ (∃[ c ∶ S ] (c ∈ˢ a) ⊓ Model._≈ˢ_ (embed c) y)) where

  open FromTheory (OrdinaryZFC.equality-reflects ground) (OrdinaryZFC.equality-realizes ground)
    (λ axiom → OrdinaryZFC.axioms ground (Forcing.AxiomSyntax.zf axiom))
    (TargetTheory.OrdinaryZFC.equality-reflects extension) (TargetTheory.OrdinaryZFC.equality-realizes extension)
    (λ axiom → TargetTheory.OrdinaryZFC.axioms extension (Forcing.AxiomSyntax.zf axiom)) lem ω hω embed members public
