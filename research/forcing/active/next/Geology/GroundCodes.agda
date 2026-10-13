{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.GroundCodes {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_ )
open import FOL.LevyHierarchy using ( checkΔ₀ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; kPairAt )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Products 𝒮 using ( Product; Cartesian )
open import Forcing.OrdinalPairSyntax 𝒮 using ( CanonicalLess; Maximum; Lex; maximumAt; lexAt )
open import Geology.Codes 𝒮 using ( Mark; DecodeStep; DecodingGraph; CanonicalOn; Codes )
open import Geology.Relations 𝒮 using ( Pairs )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.Syntax using ( _⇒̇_; ∀̇_; ∀̇∈ )
open import Forcing.Coding 𝒮 using ( entryAt; unary; unary-reading )
import FOL.ZFModel
import Forcing.Coding
import Forcing.Products
import Forcing.OrdinalPairSyntax
import Forcing.OrderTypeSyntax
import Forcing.OrdinaryOperations
import Forcing.PairProperties
import Geology.Codes
import Geology.Relations
import Geology.GroundReflect
import Geology.GroundClosure
import Geology.SmallForcing
import Forcing.GroundHierarchy
import Geology.CodeUniqueness
import Geology.BoundedSets
import Geology.GroundCoding
import Geology.PairProperties
import Forcing.OrdinalSyntax
import Forcing.OrdinaryOrdinals
import Forcing.BoundedInduction
import Forcing.ProductBounds
import Forcing.OrdinaryNaturals
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two
  four : ∀ {n} → Fin (5 + n)
  four = suc three
  five : ∀ {n} → Fin (6 + n)
  five = suc four
  six : ∀ {n} → Fin (7 + n)
  six = suc five
  seven : ∀ {n} → Fin (8 + n)
  seven = suc six

  rankSchema : Formula S 3
  rankSchema = ∀̇ (entryAt one zero two ⇒̇ ∀̇ (entryAt two zero four ⇒̇ ∀̇∈ (var one) (var zero ∈̇ var one)))

  matrixAt : Formula ⊥₀ 8
  matrixAt = kPairAt zero two three ∧̇ (kPairAt one four five ∧̇ (maximumAt two three six
    ∧̇ (maximumAt four five seven ∧̇ lexAt six seven (lexAt two four (var three ∈̇ var five)))))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Reflections = Geology.GroundReflect.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Smalls = Geology.SmallForcing.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  private module Hierarchy = Forcing.GroundHierarchy.FromZFC 𝒮 model describes using ( module OnOrdinal )
  private module Closures = Geology.GroundClosure.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Witnesses = Geology.CodeUniqueness.FromZFC 𝒮 model describes using ( canonical; canonical-on; code-witnesses )
  private module Coding = Geology.GroundCoding.FromZFC 𝒮 model describes using ( module OnHierarchy )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( member-ordinal )
  private module Induction = Forcing.BoundedInduction.FromZFC 𝒮 model describes using ( formula-induction )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model describes using ( cartesian )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( successor )

  module Ranks (θ : S) (ordinal : ⟨ Ordinal θ ⟩♯) (F : S) (stages : ⟨ Hierarchy.OnOrdinal.Stages θ ordinal F ⟩♯) where

    private module Stage = Hierarchy.OnOrdinal.AtStages θ ordinal F stages using ( below; value )

    decode-rank : (κ c A G : S) → ⟨ κ ⊆ˢ θ ⟩♯ → ⟨ Ordinal κ ⟩♯ → ⟨ DecodingGraph κ c A G ⟩♯
      → (β u s : S) → ⟨ β ∈ˢ κ ⟩♯ → ⟨ Entry β u G ⟩♯ → ⟨ Entry β s F ⟩♯ → ⟨ u ⊆ˢ s ⟩♯
    decode-rank κ c A G κθ ordκ (_ , _ , steps) β u s hβ eu es =
      subst ⟨_⟩♯ (reading β) (Induction.formula-induction κ (ordinal-transitive κ ordκ) (unary rankSchema (G ∷ F ∷ []))
        (λ β hβ ih → subst ⟨_⟩♯ (sym (reading β)) (at β hβ (λ γ hγ → subst ⟨_⟩♯ (reading γ) (ih γ hγ)))) β hβ) u eu s es
      where
      Bound : S → Ω♯ (ℓ-suc ℓ)
      Bound β = ∀̃[ u ∶ S ] Entry β u G ⇒̃ (∀̃[ s ∶ S ] Entry β s F ⇒̃ (u ⊆ˢ s))
      reading : (β : S) → ((β ∷ []) ⊨ unary rankSchema (G ∷ F ∷ [])) ≡ Bound β
      reading β = unary-reading rankSchema (G ∷ F ∷ []) β
      at : (β : S) → ⟨ β ∈ˢ κ ⟩♯ → ((γ : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Bound γ ⟩♯) → ⟨ Bound β ⟩♯
      at β hβ ih u eu s es w hw = rec¬¬ (w ∈ˢ s)
        (λ { (γ , hγ , _ , ew) → rec¬¬ (w ∈ˢ s)
          (λ { (t , et) → Stage.below γ β s w hγ es t et (ih γ hγ w ew t et) })
          (Stage.value γ (κθ γ (ordinal-transitive κ ordκ β hβ γ hγ))) })
        (fst (steps β u eu w) hw)

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Reflection = Reflections.AtGeneric B R z order U generic using ( module V; module VC; module AtBase; module Truth; 𝒱 )
    private module Small = Smalls.AtGeneric B R z order U generic using ( Vmodel )
    open Reflection using ( module V; module VC )
    module VPr = Forcing.Products Reflection.𝒱 using ( Product; Cartesian )
    module VPS = Forcing.OrdinalPairSyntax Reflection.𝒱 using ( CanonicalLess; Maximum; Lex )
    module VCodes = Geology.Codes Reflection.𝒱 using ( Mark; DecodeStep; DecodingGraph; CanonicalOn; Codes )
    module VRel = Geology.Relations Reflection.𝒱 using ( Pairs )
    private module VSets = Forcing.OrdinaryOperations.FromZFC Reflection.𝒱 Small.Vmodel Reflection.Truth.describesQ using ( hasPair; extensional )
    private module VEquality = Forcing.PairProperties.WithEquality Reflection.𝒱 (λ x y e → e) (λ x y e → e) using ( module WithPairing )
    private module VUnique = VEquality.WithPairing.WithExtensionality VSets.hasPair VSets.extensional using ( kpair-unique )
    private module VUniqueness = Geology.CodeUniqueness.FromZFC Reflection.𝒱 Small.Vmodel Reflection.Truth.describesQ using ( codes-agree )
    private module VOrdinals = Forcing.OrdinaryOrdinals.FromZFC Reflection.𝒱 Small.Vmodel Reflection.Truth.describesQ using ( member-ordinal )
    module VOrd = Forcing.OrdinalSyntax Reflection.𝒱 using ( Ordinal )
    module VB = Geology.BoundedSets Reflection.𝒱 using ( Decodes; Coded )
    module VPair = Geology.PairProperties Reflection.𝒱 using ( Bounded )
    module VS = FOL.ZFModel Reflection.𝒱 stableTruth using ( _⊆ˢ_ )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      private module Reflected = Reflection.AtBase b hb using ( module Ground; membership; ground-membership; image-member; entry-transfer; kpair-transfer; entry-reflect; kpair-reflect; transfer; subset-transfer )
      open Reflected using ( membership; image-member; entry-reflect; kpair-reflect )
      open Reflected.Ground using ( embed )

      private
        same : {v w : V.S} → ⟨ v V.≈ˢ w ⟩♯ → v ≡ w
        same e = e

        member-down : (x y : S) → ⟨ embed x V.∈ˢ embed y ⟩♯ → ⟨ x ∈ˢ y ⟩♯
        member-down x y = subst ⟨_⟩♯ (Reflected.ground-membership x y)

        entry-up : (x y F : S) → ⟨ Entry x y F ⟩♯ → ⟨ VC.Entry (embed x) (embed y) (embed F) ⟩♯
        entry-up x y F = subst ⟨_⟩♯ (sym (Reflected.entry-transfer x y F))

        entry-down : (x y F : S) → ⟨ VC.Entry (embed x) (embed y) (embed F) ⟩♯ → ⟨ Entry x y F ⟩♯
        entry-down x y F = subst ⟨_⟩♯ (Reflected.entry-transfer x y F)

        kpair-up : (p x y : S) → ⟨ KPair p x y ⟩♯ → ⟨ VC.KPair (embed p) (embed x) (embed y) ⟩♯
        kpair-up p x y = subst ⟨_⟩♯ (sym (Reflected.kpair-transfer p x y))

        kpair-down : (p x y : S) → ⟨ VC.KPair (embed p) (embed x) (embed y) ⟩♯ → ⟨ KPair p x y ⟩♯
        kpair-down p x y = subst ⟨_⟩♯ (Reflected.kpair-transfer p x y)

      cartesian-up : (κ P : S) → ⟨ Cartesian κ κ P ⟩♯ → ⟨ VPr.Cartesian (embed κ) (embed κ) (embed P) ⟩♯
      cartesian-up κ P law q′ = forward , backward
        where
        Goal : V.S → Ω♯ (ℓ-suc ℓ)
        Goal w = VPr.Product (embed κ) (embed κ) w
        lifted : (q : S) → ⟨ Product κ κ q ⟩♯ → ⟨ Goal (embed q) ⟩♯
        lifted q = map¬¬ (λ { (u , hu , rest) → embed u , image-member u κ hu ,
          map¬¬ (λ { (v , hv , pair) → embed v , image-member v κ hv , kpair-up q u v pair }) rest })
        forward : ⟨ q′ V.∈ˢ embed P ⟩♯ → ⟨ Goal q′ ⟩♯
        forward hq = rec¬¬ (Goal q′)
          (λ { (q , hq₀ , e) → subst (λ w → ⟨ Goal w ⟩♯) (same e) (lifted q (fst (law q) hq₀)) })
          (membership P q′ hq)
        at : (u v : S) → ⟨ u ∈ˢ κ ⟩♯ → ⟨ v ∈ˢ κ ⟩♯ → ⟨ VC.KPair q′ (embed u) (embed v) ⟩♯ → ⟨ q′ V.∈ˢ embed P ⟩♯
        at u v hu hv pair = subst (λ w → ⟨ w V.∈ˢ embed P ⟩♯)
          (VUnique.kpair-unique (embed (Pairing.ordered u v)) q′ (embed u) (embed v) (kpair-up _ u v (Pairing.ordered-pair u v)) pair)
          (image-member _ P (snd (law _) ∣ u , hu , ∣ v , hv , Pairing.ordered-pair u v ∣¬¬ ∣¬¬))
        backward : ⟨ Goal q′ ⟩♯ → ⟨ q′ V.∈ˢ embed P ⟩♯
        backward = rec¬¬ (q′ V.∈ˢ embed P)
          (λ { (u′ , hu′ , rest) → rec¬¬ (q′ V.∈ˢ embed P)
            (λ { (v′ , hv′ , pair) → rec¬¬ (q′ V.∈ˢ embed P)
              (λ { (u , hu , eu) → rec¬¬ (q′ V.∈ˢ embed P)
                (λ { (v , hv , ev) → at u v hu hv
                  (subst (λ w → ⟨ VC.KPair q′ (embed u) w ⟩♯) (sym (same ev)) (subst (λ w → ⟨ VC.KPair q′ w v′ ⟩♯) (sym (same eu)) pair)) })
                (membership κ v′ hv′) })
              (membership κ u′ hu′) })
            rest })

      private
        Matrix : S → S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
        Matrix p q a b c d m n = KPair p a b ∧̃ (KPair q c d ∧̃ (Maximum a b m ∧̃ (Maximum c d n ∧̃ Lex m n (Lex a c (b ∈ˢ d)))))

        Matrixᵛ : V.S → V.S → V.S → V.S → V.S → V.S → V.S → V.S → Ω♯ (ℓ-suc ℓ)
        Matrixᵛ p q a b c d m n = VC.KPair p a b ∧̃ (VC.KPair q c d ∧̃ (VPS.Maximum a b m ∧̃ (VPS.Maximum c d n ∧̃ VPS.Lex m n (VPS.Lex a c (b V.∈ˢ d)))))

        matrix-transfer : (p q a b c d m n : S) → Matrixᵛ (embed p) (embed q) (embed a) (embed b) (embed c) (embed d) (embed m) (embed n)
          ≡ Matrix p q a b c d m n
        matrix-transfer p q a b c d m n = Ω♯≡ (λ h → h) (λ h → h) ∙ Reflected.transfer matrixAt (checkΔ₀ _ tt) (p ∷ q ∷ a ∷ b ∷ c ∷ d ∷ m ∷ n ∷ []) ∙ Ω♯≡ (λ h → h) (λ h → h)

        maximum-ground : (a b : S) (m′ : V.S) → ⟨ VPS.Maximum (embed a) (embed b) m′ ⟩♯ → ⟨ ∃̄[ m ∶ S ] (embed m V.≈ˢ m′) ⟩♯
        maximum-ground a b m′ = map¬¬ (λ { (inl (e , _)) → a , sym (same e) ; (inr (e , _)) → b , sym (same e) })

      canonical-up : (p q : S) → ⟨ CanonicalLess p q ⟩♯ → ⟨ VPS.CanonicalLess (embed p) (embed q) ⟩♯
      canonical-up p q = rec¬¬ Goal λ { (a , rest) → rec¬¬ Goal (λ { (b , rest) → rec¬¬ Goal (λ { (c , rest) →
        rec¬¬ Goal (λ { (d , rest) → rec¬¬ Goal (λ { (m , rest) → rec¬¬ Goal (λ { (n , matrix) →
          produce a b c d m n matrix }) rest }) rest }) rest }) rest }) rest }
        where
        Goal : Ω♯ (ℓ-suc ℓ)
        Goal = VPS.CanonicalLess (embed p) (embed q)
        produce : (a b c d m n : S) → ⟨ Matrix p q a b c d m n ⟩♯ → ⟨ Goal ⟩♯
        produce a b c d m n matrix = ∣ embed a , ∣ embed b , ∣ embed c , ∣ embed d , ∣ embed m , ∣ embed n ,
          subst ⟨_⟩♯ (sym (matrix-transfer p q a b c d m n)) matrix ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬

      canonical-down : (p q : S) → ⟨ VPS.CanonicalLess (embed p) (embed q) ⟩♯ → ⟨ CanonicalLess p q ⟩♯
      canonical-down p q = rec¬¬ (CanonicalLess p q) λ { (a′ , rest) → rec¬¬ (CanonicalLess p q) (λ { (b′ , rest) →
        rec¬¬ (CanonicalLess p q) (λ { (c′ , rest) → rec¬¬ (CanonicalLess p q) (λ { (d′ , rest) →
          rec¬¬ (CanonicalLess p q) (λ { (m′ , rest) → rec¬¬ (CanonicalLess p q) (λ { (n′ , matrix) →
            at a′ b′ c′ d′ m′ n′ matrix }) rest }) rest }) rest }) rest }) rest }
        where
        at-ground : (a b c d m n : S) → ⟨ Matrixᵛ (embed p) (embed q) (embed a) (embed b) (embed c) (embed d) (embed m) (embed n) ⟩♯
          → ⟨ CanonicalLess p q ⟩♯
        at-ground a b c d m n matrix = ∣ a , ∣ b , ∣ c , ∣ d , ∣ m , ∣ n , subst ⟨_⟩♯ (matrix-transfer p q a b c d m n) matrix ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬
        at : (a′ b′ c′ d′ m′ n′ : V.S) → ⟨ Matrixᵛ (embed p) (embed q) a′ b′ c′ d′ m′ n′ ⟩♯ → ⟨ CanonicalLess p q ⟩♯
        at a′ b′ c′ d′ m′ n′ matrix@(pairP , pairQ , maxAB , maxCD , _) = rec¬¬ (CanonicalLess p q)
          (λ { (a , rest) → rec¬¬ (CanonicalLess p q)
            (λ { (b , ea , eb , _) → rec¬¬ (CanonicalLess p q)
              (λ { (c , rest′) → rec¬¬ (CanonicalLess p q)
                (λ { (d , ec , ed , _) →
                  let maxAB′ = subst (λ w → ⟨ VPS.Maximum (embed a) w m′ ⟩♯) (sym (same eb)) (subst (λ w → ⟨ VPS.Maximum w b′ m′ ⟩♯) (sym (same ea)) maxAB)
                      maxCD′ = subst (λ w → ⟨ VPS.Maximum (embed c) w n′ ⟩♯) (sym (same ed)) (subst (λ w → ⟨ VPS.Maximum w d′ n′ ⟩♯) (sym (same ec)) maxCD)
                  in rec¬¬ (CanonicalLess p q)
                    (λ { (m , em) → rec¬¬ (CanonicalLess p q)
                      (λ { (n , en) → at-ground a b c d m n
                        (subst (λ w → ⟨ Matrixᵛ (embed p) (embed q) (embed a) (embed b) (embed c) (embed d) (embed m) w ⟩♯) (sym (same en))
                        (subst (λ w → ⟨ Matrixᵛ (embed p) (embed q) (embed a) (embed b) (embed c) (embed d) w n′ ⟩♯) (sym (same em))
                        (subst (λ w → ⟨ Matrixᵛ (embed p) (embed q) (embed a) (embed b) (embed c) w m′ n′ ⟩♯) (sym (same ed))
                        (subst (λ w → ⟨ Matrixᵛ (embed p) (embed q) (embed a) (embed b) w d′ m′ n′ ⟩♯) (sym (same ec))
                        (subst (λ w → ⟨ Matrixᵛ (embed p) (embed q) (embed a) w c′ d′ m′ n′ ⟩♯) (sym (same eb))
                        (subst (λ w → ⟨ Matrixᵛ (embed p) (embed q) w b′ c′ d′ m′ n′ ⟩♯) (sym (same ea)) matrix)))))) })
                      (maximum-ground c d n′ maxCD′) })
                    (maximum-ground a b m′ maxAB′) })
                rest′ })
              (kpair-reflect q c′ d′ pairQ) })
            rest })
          (kpair-reflect p a′ b′ pairP)

      private module Closed = Closures.AtGeneric.AtBase B R z order U generic b hb using ( pairs-up; collapse-up; module AtHierarchy )

      canonical-on-up : (κ P Wc : S) → ⟨ CanonicalOn κ P Wc ⟩♯ → ⟨ VCodes.CanonicalOn (embed κ) (embed P) (embed Wc) ⟩♯
      canonical-on-up κ P Wc (cartesian , pairs , law) = cartesian-up κ P cartesian , Closed.pairs-up Wc pairs ,
        λ p′ q′ → forward p′ q′ , backward p′ q′
        where
        Facts : V.S → V.S → Ω♯ (ℓ-suc ℓ)
        Facts p′ q′ = (p′ V.∈ˢ embed P) ∧̃ ((q′ V.∈ˢ embed P) ∧̃ VPS.CanonicalLess p′ q′)
        lifted : (p q : S) → ⟨ Entry p q Wc ⟩♯ → ⟨ Facts (embed p) (embed q) ⟩♯
        lifted p q e = let (hp , hq , less) = fst (law p q) e in image-member p P hp , image-member q P hq , canonical-up p q less
        forward-at : (p′ q′ : V.S) (p q : S) → ⟨ embed p V.≈ˢ p′ ⟩♯ → ⟨ embed q V.≈ˢ q′ ⟩♯ → ⟨ Entry p q Wc ⟩♯ → ⟨ Facts p′ q′ ⟩♯
        forward-at p′ q′ p q ep eq e = subst (λ w → ⟨ Facts w q′ ⟩♯) (same ep) (subst (λ w → ⟨ Facts (embed p) w ⟩♯) (same eq) (lifted p q e))
        forward : (p′ q′ : V.S) → ⟨ VC.Entry p′ q′ (embed Wc) ⟩♯ → ⟨ Facts p′ q′ ⟩♯
        forward p′ q′ e = rec¬¬ (Facts p′ q′)
          (λ { (p , rest) → rec¬¬ (Facts p′ q′) (λ { (q , ep , eq , old) → forward-at p′ q′ p q ep eq old }) rest })
          (entry-reflect p′ q′ Wc e)
        backward-at : (p′ q′ : V.S) (p q : S) → ⟨ p ∈ˢ P ⟩♯ → ⟨ q ∈ˢ P ⟩♯ → ⟨ embed p V.≈ˢ p′ ⟩♯ → ⟨ embed q V.≈ˢ q′ ⟩♯
          → ⟨ VPS.CanonicalLess p′ q′ ⟩♯ → ⟨ VC.Entry p′ q′ (embed Wc) ⟩♯
        backward-at p′ q′ p q hp hq ep eq less = subst (λ w → ⟨ VC.Entry w q′ (embed Wc) ⟩♯) (same ep)
          (subst (λ w → ⟨ VC.Entry (embed p) w (embed Wc) ⟩♯) (same eq)
            (entry-up p q Wc (snd (law p q) (hp , hq , canonical-down p q
              (subst (λ w → ⟨ VPS.CanonicalLess (embed p) w ⟩♯) (sym (same eq)) (subst (λ w → ⟨ VPS.CanonicalLess w q′ ⟩♯) (sym (same ep)) less))))))
        backward : (p′ q′ : V.S) → ⟨ Facts p′ q′ ⟩♯ → ⟨ VC.Entry p′ q′ (embed Wc) ⟩♯
        backward p′ q′ (hp′ , hq′ , less) = rec¬¬ (VC.Entry p′ q′ (embed Wc))
          (λ { (p , hp , ep) → rec¬¬ (VC.Entry p′ q′ (embed Wc))
            (λ { (q , hq , eq) → backward-at p′ q′ p q hp hq ep eq less }) (membership P q′ hq′) })
          (membership P p′ hp′)

      mark-up : (c A γ β : S) → ⟨ Mark c A γ β ⟩♯ → ⟨ VCodes.Mark (embed c) (embed A) (embed γ) (embed β) ⟩♯
      mark-up c A γ β = map¬¬ (λ { (q , rest) → embed q , map¬¬ (λ { (n , pair , e , hn) →
        embed n , kpair-up q γ β pair , entry-up q n c e , image-member n A hn }) rest })

      mark-down : (c A γ β : S) → ⟨ VCodes.Mark (embed c) (embed A) (embed γ) (embed β) ⟩♯ → ⟨ Mark c A γ β ⟩♯
      mark-down c A γ β = rec¬¬ (Mark c A γ β)
        (λ { (q′ , rest) → rec¬¬ (Mark c A γ β)
          (λ { (n′ , pair , e , hn) → rec¬¬ (Mark c A γ β)
            (λ { (q , rest′) → rec¬¬ (Mark c A γ β)
              (λ { (n , eq , en , old) → ∣ q , ∣ n ,
                kpair-down q γ β (subst (λ w → ⟨ VC.KPair w (embed γ) (embed β) ⟩♯) (sym (same eq)) pair) , old ,
                member-down n A (subst (λ w → ⟨ w V.∈ˢ embed A ⟩♯) (sym (same en)) hn) ∣¬¬ ∣¬¬ })
              rest′ })
            (entry-reflect q′ n′ c e) })
          rest })

      decoding-up : (κ c A G : S) → ⟨ DecodingGraph κ c A G ⟩♯ → ⟨ VCodes.DecodingGraph (embed κ) (embed c) (embed A) (embed G) ⟩♯
      decoding-up κ c A G (pairs , coverage , steps) = pairs′ , coverage′ , steps′
        where
        PairGoal : V.S → Ω♯ (ℓ-suc ℓ)
        PairGoal p′ = ∃̄[ β ∶ V.S ] ∃̄[ v ∶ V.S ] (β V.∈ˢ embed κ) ∧̃ VC.KPair p′ β v
        pairs′ : (p′ : V.S) → ⟨ p′ V.∈ˢ embed G ⟩♯ → ⟨ PairGoal p′ ⟩♯
        pairs′ p′ hp′ = rec¬¬ (PairGoal p′)
          (λ { (p , hp , e) → subst (λ w → ⟨ PairGoal w ⟩♯) (same e)
            (map¬¬ (λ { (β , rest) → embed β , map¬¬ (λ { (v , hβ , pair) → embed v , image-member β κ hβ , kpair-up p β v pair }) rest }) (pairs p hp)) })
          (membership G p′ hp′)
        ValueGoal : V.S → Ω♯ (ℓ-suc ℓ)
        ValueGoal β′ = ∃̄[ v ∶ V.S ] VC.Entry β′ v (embed G)
        coverage′ : (β′ : V.S) → ⟨ β′ V.∈ˢ embed κ ⟩♯ → ⟨ ValueGoal β′ ⟩♯
        coverage′ β′ hβ′ = rec¬¬ (ValueGoal β′)
          (λ { (β , hβ , e) → subst (λ w → ⟨ ValueGoal w ⟩♯) (same e)
            (map¬¬ (λ { (v , entry) → embed v , entry-up β v G entry }) (coverage β hβ)) })
          (membership κ β′ hβ′)
        Member : V.S → V.S → Ω♯ (ℓ-suc ℓ)
        Member β′ w′ = ∃̄[ γ ∶ V.S ] (γ V.∈ˢ β′) ∧̃ (VCodes.Mark (embed c) (embed A) γ β′ ∧̃ VC.Entry γ w′ (embed G))
        step-out : (β v : S) → ⟨ Entry β v G ⟩♯ → (w′ : V.S) → ⟨ w′ V.∈ˢ embed v ⟩♯ → ⟨ Member (embed β) w′ ⟩♯
        step-out β v e w′ hw′ = rec¬¬ (Member (embed β) w′)
          (λ { (w , hw , ew) → subst (λ u → ⟨ Member (embed β) u ⟩♯) (same ew)
            (map¬¬ (λ { (γ , hγ , mark , entry) → embed γ , image-member γ β hγ , mark-up c A γ β mark , entry-up γ w G entry })
              (fst (steps β v e w) hw)) })
          (membership v w′ hw′)
        step-in-at : (β v : S) → ⟨ Entry β v G ⟩♯ → (w′ : V.S) (γ : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Mark c A γ β ⟩♯
          → (γ₁ w : S) → ⟨ embed γ₁ V.≈ˢ embed γ ⟩♯ → ⟨ embed w V.≈ˢ w′ ⟩♯ → ⟨ Entry γ₁ w G ⟩♯ → ⟨ w′ V.∈ˢ embed v ⟩♯
        step-in-at β v e w′ γ hγ mark γ₁ w eγ ew old = subst (λ u → ⟨ u V.∈ˢ embed v ⟩♯) (same ew)
          (image-member w v (snd (steps β v e w) ∣ γ , hγ , mark ,
            subst (λ x → ⟨ Entry x w G ⟩♯) (Reflected.Ground.injective γ₁ γ (same eγ)) old ∣¬¬))
        step-in : (β v : S) → ⟨ Entry β v G ⟩♯ → (w′ : V.S) → ⟨ Member (embed β) w′ ⟩♯ → ⟨ w′ V.∈ˢ embed v ⟩♯
        step-in β v e w′ = rec¬¬ (w′ V.∈ˢ embed v)
          (λ { (γ′ , hγ′ , mark , entry) → rec¬¬ (w′ V.∈ˢ embed v)
            (λ { (γ , hγ , eγ) → rec¬¬ (w′ V.∈ˢ embed v)
              (λ { (γ₁ , rest) → rec¬¬ (w′ V.∈ˢ embed v)
                (λ { (w , eγ₁ , ew , old) → step-in-at β v e w′ γ hγ
                  (mark-down c A γ β (subst (λ u → ⟨ VCodes.Mark (embed c) (embed A) u (embed β) ⟩♯) (sym (same eγ)) mark))
                  γ₁ w (same eγ₁ ∙ sym (same eγ)) ew old })
                rest })
              (entry-reflect γ′ w′ G entry) })
            (membership β γ′ hγ′) })
        steps-at : (β v : S) → ⟨ Entry β v G ⟩♯ → ⟨ VCodes.DecodeStep (embed c) (embed A) (embed G) (embed β) (embed v) ⟩♯
        steps-at β v e w′ = step-out β v e w′ , step-in β v e w′
        steps′ : (β′ v′ : V.S) → ⟨ VC.Entry β′ v′ (embed G) ⟩♯ → ⟨ VCodes.DecodeStep (embed c) (embed A) (embed G) β′ v′ ⟩♯
        steps′ β′ v′ e = rec¬¬ (VCodes.DecodeStep (embed c) (embed A) (embed G) β′ v′)
          (λ { (β , rest) → rec¬¬ (VCodes.DecodeStep (embed c) (embed A) (embed G) β′ v′)
            (λ { (v , eβ , ev , old) → subst (λ u → ⟨ VCodes.DecodeStep (embed c) (embed A) (embed G) u v′ ⟩♯) (same eβ)
              (subst (λ u → ⟨ VCodes.DecodeStep (embed c) (embed A) (embed G) (embed β) u ⟩♯) (same ev) (steps-at β v old)) })
            rest })
          (entry-reflect β′ v′ G e)

      module AtHierarchy (θ : S) (ordinal : ⟨ Ordinal θ ⟩♯) (F : S)
        (stages : ⟨ Hierarchy.OnOrdinal.Stages θ ordinal F ⟩♯)
        (limit : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ Naturals.successor β ∈ˢ θ ⟩♯)
        (ordinalᵛ : ⟨ VOrd.Ordinal (embed θ) ⟩♯) where

        private module Hull = Closed.AtHierarchy θ ordinal F stages limit using ( N; in-N; from-N )
        private module Stage = Hierarchy.OnOrdinal.AtStages θ ordinal F stages using ( value )
        private module Rank = Ranks θ ordinal F stages using ( decode-rank )
        open Hull using ( N; in-N; from-N )

        private
          decoded : (A κ : S) (x : V.S) → ⟨ Hierarchy.OnOrdinal.AtLimit.InV θ ordinal F stages limit A ⟩♯ → ⟨ κ ∈ˢ θ ⟩♯
            → ⟨ VCodes.Codes (embed A) (embed κ) x ⟩♯ → ⟨ x V.∈ˢ N ⟩♯
          decoded A κ x hA hκ code = rec¬¬ (x V.∈ˢ N)
            (λ { (c , rest) → rec¬¬ (x V.∈ˢ N)
              (λ { (G , collapse , graph) → with-ground c G collapse graph }) rest })
            (Witnesses.code-witnesses A κ ordκ)
            where
            ordκ : ⟨ Ordinal κ ⟩♯
            ordκ = Ordinals.member-ordinal θ κ ordinal hκ
            ordκᵛ : ⟨ VOrd.Ordinal (embed κ) ⟩♯
            ordκᵛ = VOrdinals.member-ordinal (embed θ) (embed κ) ordinalᵛ (image-member κ θ hκ)
            κθ : ⟨ κ ⊆ˢ θ ⟩♯
            κθ = ordinal-transitive θ ordinal κ hκ
            with-ground : (c G : S) → ⟨ Collapse (Products.cartesian κ κ) (Witnesses.canonical κ) c ⟩♯
              → ⟨ DecodingGraph κ c A G ⟩♯ → ⟨ x V.∈ˢ N ⟩♯
            with-ground c G collapse graph@(_ , coverage , _) = rec¬¬ (x V.∈ˢ N)
              (λ { (P′ , rest) → rec¬¬ (x V.∈ˢ N)
                (λ { (Wc′ , rest) → rec¬¬ (x V.∈ˢ N)
                  (λ { (c′ , rest) → rec¬¬ (x V.∈ˢ N)
                    (λ { (G′ , rest) → rec¬¬ (x V.∈ˢ N)
                      (λ { (β₀′ , canon′ , collapse′ , graph′ , hβ₀′ , ex′) → at P′ Wc′ c′ G′ β₀′ canon′ collapse′ graph′ hβ₀′ ex′ })
                      rest })
                    rest })
                  rest })
                rest })
              code
              where
              at : (P′ Wc′ c′ G′ β₀′ : V.S) → ⟨ VCodes.CanonicalOn (embed κ) P′ Wc′ ⟩♯
                → ⟨ Forcing.OrderTypeSyntax.Collapse Reflection.𝒱 P′ Wc′ c′ ⟩♯
                → ⟨ VCodes.DecodingGraph (embed κ) c′ (embed A) G′ ⟩♯ → ⟨ β₀′ V.∈ˢ embed κ ⟩♯
                → ⟨ VC.Entry β₀′ x G′ ⟩♯ → ⟨ x V.∈ˢ N ⟩♯
              at P′ Wc′ c′ G′ β₀′ canon′ collapse′ graph′ hβ₀′ ex′ = rec¬¬ (x V.∈ˢ N)
                (λ { (β , hβ , eβ) → rec¬¬ (x V.∈ˢ N)
                  (λ { (u , eu) → rec¬¬ (x V.∈ˢ N)
                    (λ { (s , es) → finish β u s hβ eβ eu es })
                    (Stage.value β (κθ β hβ)) })
                  (coverage β hβ) })
                (membership κ β₀′ hβ₀′)
                where
                finish : (β u s : S) → ⟨ β ∈ˢ κ ⟩♯ → ⟨ embed β V.≈ˢ β₀′ ⟩♯ → ⟨ Entry β u G ⟩♯ → ⟨ Entry β s F ⟩♯ → ⟨ x V.∈ˢ N ⟩♯
                finish β u s hβ eβ eu es = subst (λ w → ⟨ w V.∈ˢ N ⟩♯) (sym agree)
                  (in-N u ∣ β , κθ β hβ , ∣ s , es , Rank.decode-rank κ c A G κθ ordκ graph β u s hβ eu es ∣¬¬ ∣¬¬)
                  where
                  agree : x ≡ embed u
                  agree = VUniqueness.codes-agree (embed A) (embed κ) x (embed u) P′ Wc′ c′ G′ β₀′
                    (embed (Products.cartesian κ κ)) (embed (Witnesses.canonical κ)) (embed c) (embed G) ordκᵛ
                    canon′ collapse′ graph′ hβ₀′ ex′
                    (canonical-on-up κ _ _ (Witnesses.canonical-on κ))
                    (Closed.collapse-up _ _ c collapse)
                    (decoding-up κ c A G graph)
                    (subst (λ w → ⟨ VC.Entry w (embed u) (embed G) ⟩♯) (same eβ) (entry-up β u G eu))

        decodes : ⟨ VB.Decodes VCodes.Codes N (embed θ) ⟩♯
        decodes A′ κ′ x hA hκ code = rec¬¬ (x V.∈ˢ N)
          (λ { (A , inside , eA) → rec¬¬ (x V.∈ˢ N)
            (λ { (κ , hκ₀ , eκ) → decoded A κ x inside hκ₀
              (subst (λ w → ⟨ VCodes.Codes w (embed κ) x ⟩♯) (sym (same eA))
                (subst (λ w → ⟨ VCodes.Codes A′ w x ⟩♯) (sym (same eκ)) code)) })
            (membership θ κ′ hκ) })
          (from-N A′ hA)

        module WithClosure (closure : ⟨ Geology.GroundCoding.CodingClosed 𝒮 θ F ⟩♯) where

          private module Ground = Coding.OnHierarchy θ ordinal F stages limit closure using ( coding )

          private
            Goal : V.S → Ω♯ (ℓ-suc ℓ)
            Goal x′ = ∃̄[ A′ ∶ V.S ] ∃̄[ κ′ ∶ V.S ] (A′ V.∈ˢ N) ∧̃ ((κ′ V.∈ˢ embed θ) ∧̃ (VPair.Bounded (embed θ) A′ ∧̃ VCodes.Codes A′ κ′ x′))

            codes-up : (A κ y : S) → ⟨ Codes A κ y ⟩♯ → ⟨ VCodes.Codes (embed A) (embed κ) (embed y) ⟩♯
            codes-up A κ y = rec¬¬ (VCodes.Codes (embed A) (embed κ) (embed y)) λ { (P , rest) → rec¬¬ (VCodes.Codes (embed A) (embed κ) (embed y))
              (λ { (Wc , rest) → rec¬¬ (VCodes.Codes (embed A) (embed κ) (embed y)) (λ { (c , rest) → rec¬¬ (VCodes.Codes (embed A) (embed κ) (embed y))
                (λ { (G , rest) → rec¬¬ (VCodes.Codes (embed A) (embed κ) (embed y))
                  (λ { (β₀ , canon , collapse , graph , hβ₀ , ey) → produce P Wc c G β₀ canon collapse graph hβ₀ ey }) rest }) rest }) rest }) rest }
              where
              produce : (P Wc c G β₀ : S) → ⟨ CanonicalOn κ P Wc ⟩♯ → ⟨ Collapse P Wc c ⟩♯ → ⟨ DecodingGraph κ c A G ⟩♯
                → ⟨ β₀ ∈ˢ κ ⟩♯ → ⟨ Entry β₀ y G ⟩♯ → ⟨ VCodes.Codes (embed A) (embed κ) (embed y) ⟩♯
              produce P Wc c G β₀ canon collapse graph hβ₀ ey = ∣ embed P , ∣ embed Wc , ∣ embed c , ∣ embed G , ∣ embed β₀ ,
                canonical-on-up κ P Wc canon , Closed.collapse-up P Wc c collapse , decoding-up κ c A G graph ,
                image-member β₀ κ hβ₀ , entry-up β₀ y G ey ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬

            bounded-up : (A : S) → ⟨ Geology.PairProperties.Bounded 𝒮 θ A ⟩♯ → ⟨ VPair.Bounded (embed θ) (embed A) ⟩♯
            bounded-up A = map¬¬ (λ { (α , hα , sub) → embed α , image-member α θ hα , subst ⟨_⟩♯ (sym (Reflected.subset-transfer A α)) sub })

            lifted : (y : S) → ⟨ Coding.OnHierarchy.Coded θ ordinal F stages limit closure y ⟩♯ → ⟨ Goal (embed y) ⟩♯
            lifted y = map¬¬ (λ { (A , rest) → embed A , map¬¬ (λ { (κ , hA , hκ , bounded , code) →
              embed κ , in-N A hA , image-member κ θ hκ , bounded-up A bounded , codes-up A κ y code }) rest })

          coded : ⟨ VB.Coded VCodes.Codes N (embed θ) ⟩♯
          coded x′ hx′ = rec¬¬ (Goal x′)
            (λ { (y , hy , e) → subst (λ w → ⟨ Goal w ⟩♯) (same e) (lifted y (Ground.coding y hy)) })
            (from-N x′ hx′)
