{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ChoiceForcing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.NameSeparations 𝒮 using ( Source )
open import Forcing.MinSelection 𝒮 using ( MinMember )
open import Forcing.WellOrder 𝒮 using ( WellOrder; HasWellOrder )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.MinSelection
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.NameChoices
import Forcing.Names
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  where

  private module Roots = Forcing.NameChoices.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Equality = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry; support-entry )
  private module Minima = Forcing.MinSelection.WithSeparation 𝒮 separate using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Choices = Roots.AtOrder B R z order using ( minimum-unique; module AtSupport )
    private module Atomic = Equality.AtOrder B R z order using ( equality-dense; equality-lower; membership-entry; membership-left; membership-right; symmetric; module Regularity )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl; below-trans )
    private module Minimum = Minima.AtOrder B R z order using ( minimum-density; minimum-lower )

    Nonempty : (τ b : S) → Ω♯ (ℓ-suc ℓ)
    Nonempty τ b = ∀̃[ p ∶ S ] Below B R z p b ⇒̃
      (∀̃[ t ∶ S ] Name B t ⇒̃ (MemForce B R z p t τ ⇒̃
        Conditions.Dense (λ q → ∃̄[ s ∶ S ] Name B s ∧̃ MemForce B R z q s t) p))

    Disjoint : (τ b : S) → Ω♯ (ℓ-suc ℓ)
    Disjoint τ b = ∀̃[ p ∶ S ] Below B R z p b ⇒̃
      (∀̃[ t ∶ S ] Name B t ⇒̃ (MemForce B R z p t τ ⇒̃
        (∀̃[ w ∶ S ] Name B w ⇒̃ (MemForce B R z p w τ ⇒̃
          (∀̃[ y ∶ S ] Name B y ⇒̃ (MemForce B R z p y t ⇒̃
            (MemForce B R z p y w ⇒̃ EqForce B R z p t w)))))))

    Unique : (C t v p : S) → Ω♯ (ℓ-suc ℓ)
    Unique C t v p = ∀̃[ q ∶ S ] Below B R z q p ⇒̃
      (∀̃[ y ∶ S ] Name B y ⇒̃ ((MemForce B R z q y C ∧̃ MemForce B R z q y t) ⇒̃ EqForce B R z q y v))

    Selected : (C t p : S) → Ω♯ (ℓ-suc ℓ)
    Selected C t p = ∃̄[ v ∶ S ] Name B v ∧̃
      ((MemForce B R z p v C ∧̃ MemForce B R z p v t) ∧̃ Unique C t v p)

    Transversal : (τ C b : S) → Ω♯ (ℓ-suc ℓ)
    Transversal τ C b = ∀̃[ p ∶ S ] Below B R z p b ⇒̃
      (∀̃[ t ∶ S ] Name B t ⇒̃ (MemForce B R z p t τ ⇒̃ Conditions.Dense (Selected C t) p))

    module AtSupport (τ A : S) (hτA : ⟨ τ ∈ˢ A ⟩♯) (supported : ⟨ Support B A ⟩♯)
      (W : S) (well : ⟨ WellOrder A W ⟩♯) where

      private
        hτ : ⟨ Name B τ ⟩♯
        hτ = ∣ A , hτA , supported ∣¬¬

      module Root = Choices.AtSupport A W τ supported hτ using ( choiceRoot; member-density; minimum-member; choice-root-name )
      private
        source-info : (p t : S) → ⟨ Source B R z τ t p ⟩♯
          → ⟨ Name B t ∧̃ MemForce B R z p t τ ⟩♯
        source-info p t = rec¬¬ (Name B t ∧̃ MemForce B R z p t τ)
          (λ { (c , entry , below) → fst (Names.name-entry B τ t c hτ entry) ,
            Atomic.membership-entry p t τ c (fst below) (fst (Names.name-entry B τ t c hτ entry))
              (snd (Names.name-entry B τ t c hτ entry)) entry (snd (snd below)) })

      selected-unique : (b : S) → ⟨ Positive B z b ⟩♯ → ⟨ Disjoint τ b ⟩♯
        → (p t a v : S) → ⟨ Below B R z p b ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Name B a ⟩♯ → ⟨ Name B v ⟩♯
        → ⟨ Source B R z τ a p ⟩♯ → ⟨ MinMember B R z A W p v a ⟩♯
        → ⟨ EqForce B R z p t a ⟩♯ → ⟨ Unique Root.choiceRoot t v p ⟩♯
      selected-unique b positive disjoint p t a v hp ht ha hv source minimum equal q hq y hy member =
        Atomic.equality-dense y v hy hv q (fst hq)
          (λ r hr → rec¬¬ (target r)
            (λ { (k , hk , found) → rec¬¬ (target r)
              (λ { (s , targets) → map¬¬
                (λ { (w , same , from-source , chosen) → k , hk ,
                  follow r hr k s w hk same from-source chosen }) targets }) found })
            (Root.member-density y q (fst member) r hr))
        where
        target : S → Ω♯ (ℓ-suc ℓ)
        target r = ∃̄[ k ∶ S ] Below B R z k r ∧̃ EqForce B R z k y v

        follow : (r : S) → ⟨ Below B R z r q ⟩♯ → (k s w : S) → ⟨ Below B R z k r ⟩♯
          → ⟨ EqForce B R z k y s ⟩♯ → ⟨ Source B R z τ w k ⟩♯
          → ⟨ MinMember B R z A W k s w ⟩♯ → ⟨ EqForce B R z k y v ⟩♯
        follow r hr k s w hk same from-source chosen = subst (λ u → ⟨ EqForce B R z k y u ⟩♯) identical same
          where
          hkp : ⟨ Below B R z k p ⟩♯
          hkp = Conditions.below-trans p q k (fst hp)
            (Conditions.below-trans q r k (fst hq) hk hr) hq
          hkb : ⟨ Below B R z k b ⟩♯
          hkb = Conditions.below-trans b p k (fst positive) hkp hp
          hs : ⟨ Name B s ⟩♯
          hs = ∣ A , fst chosen , supported ∣¬¬
          hw : ⟨ Name B w ⟩♯
          hw = fst (source-info k w from-source)
          y-in-w : ⟨ MemForce B R z k y w ⟩♯
          y-in-w = Atomic.membership-left k s y w hs hy hw (Atomic.symmetric k y s hy hs same) (fst (snd chosen))
          y-in-a : ⟨ MemForce B R z k y a ⟩♯
          y-in-a = Atomic.membership-right k y t a hy ht ha (Atomic.equality-lower t a ht ha p k (fst hp) hkp equal)
            (Atomic.Regularity.membership-lower y t q k (fst hq)
              (Conditions.below-trans q r k (fst hq) hk hr) (snd member))
          same-cell : ⟨ EqForce B R z k w a ⟩♯
          same-cell = disjoint k hkb w hw (snd (source-info k w from-source)) a ha
            (Atomic.Regularity.membership-lower a τ p k (fst hp) hkp (snd (source-info p a source))) y hy y-in-w y-in-a
          identical : s ≡ v
          identical = Choices.minimum-unique A W well k s w v a (fst hk , fst (snd hk)) hs hw hv ha
            chosen (Minimum.minimum-lower A W v a p k (fst hp) hkp minimum) same-cell

      transversal-forcing : (b : S) → ⟨ Positive B z b ⟩♯ → ⟨ Nonempty τ b ⟩♯ → ⟨ Disjoint τ b ⟩♯
        → ⟨ Transversal τ Root.choiceRoot b ⟩♯
      transversal-forcing b positive inhabited disjoint p hp t ht member q hq = rec¬¬ target
        (λ { (r , children) → rec¬¬ target
          (λ { (a , weights) → rec¬¬ target
            (λ { (c , hr , entry , hrc , equal) → from-source r a c hr entry hrc equal }) weights }) children })
        (snd member q hq)
        where
        target : Ω♯ (ℓ-suc ℓ)
        target = ∃̄[ w ∶ S ] Below B R z w q ∧̃ Selected Root.choiceRoot t w

        from-source : (r a c : S) → ⟨ Below B R z r q ⟩♯ → ⟨ Entry a c τ ⟩♯ → ⟨ Entry r c R ⟩♯
          → ⟨ EqForce B R z r t a ⟩♯ → ⟨ target ⟩♯
        from-source r a c hr entry hrc equal = rec¬¬ target
          (λ { (u , hu , found) → rec¬¬ target
            (λ { (y , hy , member-a) → from-nonempty u hu y hy member-a }) found })
          (inhabited r hrb a ha
            (Atomic.membership-entry r a τ c (fst hr) ha (snd a-info) entry hrc)
            r (Conditions.below-refl r (fst hr) (fst (snd hr))))
          where
          a-info : ⟨ (a ∈ˢ A) ∧̃ (c ∈ˢ B) ⟩♯
          a-info = Names.support-entry B A τ a c supported hτA entry
          ha : ⟨ Name B a ⟩♯
          ha = ∣ A , fst a-info , supported ∣¬¬
          hrb : ⟨ Below B R z r b ⟩♯
          hrb = Conditions.below-trans b p r (fst positive)
            (Conditions.below-trans p q r (fst hp) hr hq) hp

          from-nonempty : (u : S) → ⟨ Below B R z u r ⟩♯ → (y : S) → ⟨ Name B y ⟩♯
            → ⟨ MemForce B R z u y a ⟩♯ → ⟨ target ⟩♯
          from-nonempty u hu y hy member-a = rec¬¬ target
            (λ { (v , children) → rec¬¬ target
              (λ { (s , weights) → rec¬¬ target
                (λ { (d , hv , entry-s , hvd , same) → from-child v s d hv entry-s hvd }) weights }) children })
            (snd member-a u (Conditions.below-refl u (fst hu) (fst (snd hu))))
            where
            from-child : (v s d : S) → ⟨ Below B R z v u ⟩♯ → ⟨ Entry s d a ⟩♯
              → ⟨ Entry v d R ⟩♯ → ⟨ target ⟩♯
            from-child v s d hv entry-s hvd = map¬¬
              (λ { (w , hw , minima) → w , Conditions.below-trans q r w (fst hq) (w-below-r w hw) hr ,
                map¬¬ (λ { (k , minimum) → assemble w hw k minimum }) minima })
              (Minimum.minimum-density A W well v s a (fst s-info)
                (Atomic.membership-entry v s a d (fst hv) ∣ A , fst s-info , supported ∣¬¬ (snd s-info) entry-s hvd)
                v (Conditions.below-refl v (fst hv) (fst (snd hv))))
              where
              s-info : ⟨ (s ∈ˢ A) ∧̃ (d ∈ˢ B) ⟩♯
              s-info = Names.support-entry B A a s d supported (fst a-info) entry-s
              w-below-r : (w : S) → ⟨ Below B R z w v ⟩♯ → ⟨ Below B R z w r ⟩♯
              w-below-r w hw = Conditions.below-trans r u w (fst hr)
                (Conditions.below-trans u v w (fst hu) hw hv) hu

              assemble : (w : S) → ⟨ Below B R z w v ⟩♯ → (k : S) → ⟨ MinMember B R z A W w k a ⟩♯
                → Σ[ k' ∶ S ] ⟨ Name B k' ∧̃
                  ((MemForce B R z w k' Root.choiceRoot ∧̃ MemForce B R z w k' t) ∧̃ Unique Root.choiceRoot t k' w) ⟩♯
              assemble w hw k minimum = k , hk ,
                (Root.minimum-member w k a source-a minimum ,
                  Atomic.membership-right w k a t hk ha ht (Atomic.symmetric w t a ht ha same-cell) (fst (snd minimum))) ,
                selected-unique b positive disjoint w t a k
                  (Conditions.below-trans b r w (fst positive) (w-below-r w hw) hrb) ht ha hk source-a minimum same-cell
                where
                hk : ⟨ Name B k ⟩♯
                hk = ∣ A , fst minimum , supported ∣¬¬
                source-a : ⟨ Source B R z τ a w ⟩♯
                source-a = ∣ c , entry , fst hw , fst (snd hw) ,
                  ConditionOrder.transitive order w r c (fst hw) (fst hr) (snd a-info)
                    (snd (snd (w-below-r w hw))) hrc ∣¬¬
                same-cell : ⟨ EqForce B R z w t a ⟩♯
                same-cell = Atomic.equality-lower t a ht ha r w (fst hr) (w-below-r w hw) equal

    abstract
      choice-name : (well-order : HasWellOrder) (τ b : S) → ⟨ Name B τ ⟩♯ → ⟨ Positive B z b ⟩♯
        → ⟨ Nonempty τ b ⟩♯ → ⟨ Disjoint τ b ⟩♯ → ⟨ ∃̄[ C ∶ S ] Name B C ∧̃ Transversal τ C b ⟩♯
      choice-name well-order τ b hτ positive inhabited disjoint = rec¬¬ target
        (λ { (A , hτA , supported) → map¬¬
          (λ { (W , well) → assemble A hτA supported W well }) (well-order A) }) hτ
        where
        target : Ω♯ (ℓ-suc ℓ)
        target = ∃̄[ C ∶ S ] Name B C ∧̃ Transversal τ C b
        assemble : (A : S) (hτA : ⟨ τ ∈ˢ A ⟩♯) (supported : ⟨ Support B A ⟩♯)
          → (W : S) (well : ⟨ WellOrder A W ⟩♯) → Σ[ C ∶ S ] ⟨ Name B C ∧̃ Transversal τ C b ⟩♯
        assemble A hτA supported W well = Actual.Root.choiceRoot , Actual.Root.choice-root-name ,
          Actual.transversal-forcing b positive inhabited disjoint
          where
          module Actual = AtSupport τ A hτA supported W well using ( transversal-forcing; module Root )
