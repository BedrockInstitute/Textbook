{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.GroundClosure {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Geology.PairProperties 𝒮 using ( Intersection; Restriction; Starts )
open import Geology.Relations 𝒮 using ( Pairs; Image; Converse; Composite; MembershipOn )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse )
import Geology.PairProperties
import Geology.Relations
import Geology.GroundReflect
import Forcing.GroundHierarchy
import Geology.Operations
import Forcing.OrdinaryNaturals
import Forcing.OrderTypeSyntax
import Forcing.RecursionSyntax
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Reflections = Geology.GroundReflect.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Hierarchy = Forcing.GroundHierarchy.FromZFC 𝒮 model describes using ( module OnOrdinal )
  private module Ops = Geology.Operations.FromZFC 𝒮 model describes using ( carrier; image; image-law; image-below; converse; converse-law; converse-below; composite; composite-law; composite-below; membership; membership-law; membership-below; meet; meet-law; meet-below; restriction; restriction-law; restriction-below; cartesian )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( successor )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Reflection = Reflections.AtGeneric B R z order U generic using ( module V; module VC; module AtBase; 𝒱 )
    open Reflection using ( module V; module VC )
    module VR = Geology.Relations Reflection.𝒱 using ( Pairs; Image; Converse; Composite; MembershipOn; ImageClosed; ConverseClosed; CompositeClosed; MembershipClosed )
    module VP = Geology.PairProperties Reflection.𝒱 using ( Intersection; Restriction; Starts; IntersectionClosed; RestrictionClosed )
    module VT = Forcing.OrderTypeSyntax Reflection.𝒱 using ( Collapse; Body )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      open Reflection.AtBase b hb using ( module Ground; membership; ground-membership; image-member; entry-transfer; kpair-transfer; entry-reflect; kpair-reflect )
      open Ground using ( embed )

      private
        same : {v w : V.S} → ⟨ v V.≈ˢ w ⟩♯ → v ≡ w
        same e = e

        entry-up : (x y F : S) → ⟨ Entry x y F ⟩♯ → ⟨ VC.Entry (embed x) (embed y) (embed F) ⟩♯
        entry-up x y F = subst ⟨_⟩♯ (sym (entry-transfer x y F))

        kpair-up : (p x y : S) → ⟨ KPair p x y ⟩♯ → ⟨ VC.KPair (embed p) (embed x) (embed y) ⟩♯
        kpair-up p x y = subst ⟨_⟩♯ (sym (kpair-transfer p x y))

        member-down : (x y : S) → ⟨ embed x V.∈ˢ embed y ⟩♯ → ⟨ x ∈ˢ y ⟩♯
        member-down x y = subst ⟨_⟩♯ (ground-membership x y)

        entry-down : (x y F : S) → ⟨ VC.Entry (embed x) (embed y) (embed F) ⟩♯ → ⟨ Entry x y F ⟩♯
        entry-down x y F = subst ⟨_⟩♯ (entry-transfer x y F)

      pairs-up : (G : S) → ⟨ Pairs G ⟩♯ → ⟨ VR.Pairs (embed G) ⟩♯
      pairs-up G pairs q hq = rec¬¬ (Goal q) (λ { (p , hp , e) → at p hp e }) (membership G q hq)
        where
        Goal : V.S → Ω♯ (ℓ-suc ℓ)
        Goal w = ∃̄[ x ∶ V.S ] ∃̄[ y ∶ V.S ] VC.KPair w x y
        lifted : (p : S) → ⟨ ∃̄[ x ∶ S ] ∃̄[ y ∶ S ] KPair p x y ⟩♯ → ⟨ Goal (embed p) ⟩♯
        lifted p = map¬¬ (λ { (x , rest) → embed x , map¬¬ (λ { (y , pair) → embed y , kpair-up p x y pair }) rest })
        at : (p : S) → ⟨ p ∈ˢ G ⟩♯ → ⟨ embed p V.≈ˢ q ⟩♯ → ⟨ Goal q ⟩♯
        at p hp e = subst (λ w → ⟨ Goal w ⟩♯) (same e) (lifted p (pairs p hp))

      image-up : (F X Y : S) → ⟨ Image F X Y ⟩♯ → ⟨ VR.Image (embed F) (embed X) (embed Y) ⟩♯
      image-up F X Y law v = forward , backward
        where
        Source : V.S → Ω♯ (ℓ-suc ℓ)
        Source w = ∃̄[ x′ ∶ V.S ] (x′ V.∈ˢ embed X) ∧̃ VC.Entry x′ w (embed F)
        lifted : (c : S) → ⟨ ∃̄[ a ∶ S ] (a ∈ˢ X) ∧̃ Entry a c F ⟩♯ → ⟨ Source (embed c) ⟩♯
        lifted c = map¬¬ (λ { (a , ha , entry) → embed a , image-member a X ha , entry-up a c F entry })
        forward-at : (c : S) → ⟨ c ∈ˢ Y ⟩♯ → ⟨ embed c V.≈ˢ v ⟩♯ → ⟨ Source v ⟩♯
        forward-at c hc e = subst (λ w → ⟨ Source w ⟩♯) (same e) (lifted c (fst (law c) hc))
        forward : ⟨ v V.∈ˢ embed Y ⟩♯ → ⟨ Source v ⟩♯
        forward hv = rec¬¬ (Source v) (λ { (c , hc , e) → forward-at c hc e }) (membership Y v hv)
        backward-at : (x′ : V.S) → ⟨ x′ V.∈ˢ embed X ⟩♯ → (a c : S) → ⟨ embed a V.≈ˢ x′ ⟩♯ → ⟨ embed c V.≈ˢ v ⟩♯
          → ⟨ Entry a c F ⟩♯ → ⟨ v V.∈ˢ embed Y ⟩♯
        backward-at x′ hx′ a c ax cv old = subst (λ w → ⟨ w V.∈ˢ embed Y ⟩♯) (same cv)
          (image-member c Y (snd (law c) ∣ a , member-down a X (subst (λ w → ⟨ w V.∈ˢ embed X ⟩♯) (sym (same ax)) hx′) , old ∣¬¬))
        backward : ⟨ Source v ⟩♯ → ⟨ v V.∈ˢ embed Y ⟩♯
        backward = rec¬¬ (v V.∈ˢ embed Y)
          (λ { (x′ , hx′ , entry) → rec¬¬ (v V.∈ˢ embed Y)
            (λ { (a , rest) → rec¬¬ (v V.∈ˢ embed Y)
              (λ { (c , ax , cv , old) → backward-at x′ hx′ a c ax cv old }) rest })
            (entry-reflect x′ v F entry) })

      converse-up : (F G : S) → ⟨ Converse F G ⟩♯ → ⟨ VR.Converse (embed F) (embed G) ⟩♯
      converse-up F G (pairs , law) = pairs-up G pairs , λ x′ y′ →
        (λ entry → rec¬¬ (VC.Entry y′ x′ (embed F))
          (λ { (a , rest) → rec¬¬ (VC.Entry y′ x′ (embed F))
            (λ { (c , ax , cy , old) → subst (λ w → ⟨ VC.Entry w x′ (embed F) ⟩♯) (same cy)
              (subst (λ w → ⟨ VC.Entry (embed c) w (embed F) ⟩♯) (same ax) (entry-up c a F (fst (law a c) old))) })
            rest })
          (entry-reflect x′ y′ G entry)) ,
        (λ entry → rec¬¬ (VC.Entry x′ y′ (embed G))
          (λ { (a , rest) → rec¬¬ (VC.Entry x′ y′ (embed G))
            (λ { (c , ay , cx , old) → subst (λ w → ⟨ VC.Entry w y′ (embed G) ⟩♯) (same cx)
              (subst (λ w → ⟨ VC.Entry (embed c) w (embed G) ⟩♯) (same ay) (entry-up c a G (snd (law c a) old))) })
            rest })
          (entry-reflect y′ x′ F entry))

      composite-up : (F G H : S) → ⟨ Composite F G H ⟩♯ → ⟨ VR.Composite (embed F) (embed G) (embed H) ⟩♯
      composite-up F G H (pairs , law) = pairs-up H pairs , λ x′ z′ → forward x′ z′ , backward x′ z′
        where
        Middle : V.S → V.S → Ω♯ (ℓ-suc ℓ)
        Middle x′ z′ = ∃̄[ y′ ∶ V.S ] VC.Entry x′ y′ (embed F) ∧̃ VC.Entry y′ z′ (embed G)
        lifted : (a c : S) → ⟨ ∃̄[ y ∶ S ] Entry a y F ∧̃ Entry y c G ⟩♯ → ⟨ Middle (embed a) (embed c) ⟩♯
        lifted a c = map¬¬ (λ { (y , left , right) → embed y , entry-up a y F left , entry-up y c G right })
        forward-at : (x′ z′ : V.S) (a c : S) → ⟨ embed a V.≈ˢ x′ ⟩♯ → ⟨ embed c V.≈ˢ z′ ⟩♯ → ⟨ Entry a c H ⟩♯
          → ⟨ Middle x′ z′ ⟩♯
        forward-at x′ z′ a c ax cz old = subst (λ w → ⟨ Middle w z′ ⟩♯) (same ax)
          (subst (λ w → ⟨ Middle (embed a) w ⟩♯) (same cz) (lifted a c (fst (law a c) old)))
        forward : (x′ z′ : V.S) → ⟨ VC.Entry x′ z′ (embed H) ⟩♯ → ⟨ Middle x′ z′ ⟩♯
        forward x′ z′ entry = rec¬¬ (Middle x′ z′)
          (λ { (a , rest) → rec¬¬ (Middle x′ z′)
            (λ { (c , ax , cz , old) → forward-at x′ z′ a c ax cz old }) rest })
          (entry-reflect x′ z′ H entry)
        joined : (a c c′ d : S) → c ≡ c′ → ⟨ Entry a c F ⟩♯ → ⟨ Entry c′ d G ⟩♯ → ⟨ Entry a d H ⟩♯
        joined a c c′ d mid left right = snd (law a d) ∣ c , left , subst (λ w → ⟨ Entry w d G ⟩♯) (sym mid) right ∣¬¬
        backward-at : (x′ y′ z′ : V.S) (a c c′ d : S) → ⟨ embed a V.≈ˢ x′ ⟩♯ → ⟨ embed c V.≈ˢ y′ ⟩♯
          → ⟨ embed c′ V.≈ˢ y′ ⟩♯ → ⟨ embed d V.≈ˢ z′ ⟩♯ → ⟨ Entry a c F ⟩♯ → ⟨ Entry c′ d G ⟩♯
          → ⟨ VC.Entry x′ z′ (embed H) ⟩♯
        backward-at x′ y′ z′ a c c′ d ax cy cy′ dz left right = subst (λ w → ⟨ VC.Entry w z′ (embed H) ⟩♯) (same ax)
          (subst (λ w → ⟨ VC.Entry (embed a) w (embed H) ⟩♯) (same dz)
            (entry-up a d H (joined a c c′ d (Ground.injective c c′ (same cy ∙ sym (same cy′))) left right)))
        backward : (x′ z′ : V.S) → ⟨ Middle x′ z′ ⟩♯ → ⟨ VC.Entry x′ z′ (embed H) ⟩♯
        backward x′ z′ = rec¬¬ (VC.Entry x′ z′ (embed H))
          (λ { (y′ , left , right) → rec¬¬ (VC.Entry x′ z′ (embed H))
            (λ { (a , rest) → rec¬¬ (VC.Entry x′ z′ (embed H))
              (λ { (c , ax , cy , oldL) → rec¬¬ (VC.Entry x′ z′ (embed H))
                (λ { (c′ , rest′) → rec¬¬ (VC.Entry x′ z′ (embed H))
                  (λ { (d , cy′ , dz , oldR) → backward-at x′ y′ z′ a c c′ d ax cy cy′ dz oldL oldR }) rest′ })
                (entry-reflect y′ z′ G right) })
              rest })
            (entry-reflect x′ y′ F left) })

      membership-up : (C E : S) → ⟨ MembershipOn C E ⟩♯ → ⟨ VR.MembershipOn (embed C) (embed E) ⟩♯
      membership-up C E (pairs , law) = pairs-up E pairs , λ x′ y′ →
        (λ entry → rec¬¬ ((x′ V.∈ˢ embed C) ∧̃ ((y′ V.∈ˢ embed C) ∧̃ (x′ V.∈ˢ y′)))
          (λ { (a , rest) → rec¬¬ ((x′ V.∈ˢ embed C) ∧̃ ((y′ V.∈ˢ embed C) ∧̃ (x′ V.∈ˢ y′)))
            (λ { (c , ax , cy , old) → let (ha , hc , ac) = fst (law a c) old in
              subst (λ w → ⟨ w V.∈ˢ embed C ⟩♯) (same ax) (image-member a C ha) ,
              subst (λ w → ⟨ w V.∈ˢ embed C ⟩♯) (same cy) (image-member c C hc) ,
              subst (λ w → ⟨ w V.∈ˢ y′ ⟩♯) (same ax) (subst (λ w → ⟨ embed a V.∈ˢ w ⟩♯) (same cy) (image-member a c ac)) })
            rest })
          (entry-reflect x′ y′ E entry)) ,
        (λ { (hx , hy , xy) → rec¬¬ (VC.Entry x′ y′ (embed E))
          (λ { (a , ha , ax) → rec¬¬ (VC.Entry x′ y′ (embed E))
            (λ { (c , hc , cy) → subst (λ w → ⟨ VC.Entry w y′ (embed E) ⟩♯) (same ax)
              (subst (λ w → ⟨ VC.Entry (embed a) w (embed E) ⟩♯) (same cy)
                (entry-up a c E (snd (law a c) (ha , hc , member-down a c
                  (subst (λ w → ⟨ embed a V.∈ˢ w ⟩♯) (sym (same cy)) (subst (λ w → ⟨ w V.∈ˢ y′ ⟩♯) (sym (same ax)) xy)))))) })
            (membership C y′ hy) })
          (membership C x′ hx) })

      meet-up : (A C D : S) → ⟨ Intersection A C D ⟩♯ → ⟨ VP.Intersection (embed A) (embed C) (embed D) ⟩♯
      meet-up A C D law v =
        (λ hv → rec¬¬ ((v V.∈ˢ embed A) ∧̃ (v V.∈ˢ embed C))
          (λ { (c , hc , e) → let (cA , cC) = fst (law c) hc in
            subst (λ w → ⟨ w V.∈ˢ embed A ⟩♯) (same e) (image-member c A cA) ,
            subst (λ w → ⟨ w V.∈ˢ embed C ⟩♯) (same e) (image-member c C cC) })
          (membership D v hv)) ,
        (λ { (hA , hC) → rec¬¬ (v V.∈ˢ embed D)
          (λ { (c , cA , e) → subst (λ w → ⟨ w V.∈ˢ embed D ⟩♯) (same e)
            (image-member c D (snd (law c) (cA , member-down c C (subst (λ w → ⟨ w V.∈ˢ embed C ⟩♯) (sym (same e)) hC)))) })
          (membership A v hA) })

      restriction-up : (F A G : S) → ⟨ Restriction F A G ⟩♯ → ⟨ VP.Restriction (embed F) (embed A) (embed G) ⟩♯
      restriction-up F A G law q =
        (λ hq → rec¬¬ ((q V.∈ˢ embed F) ∧̃ VP.Starts q (embed A))
          (λ { (p , hp , e) → let (pF , starts) = fst (law p) hp in
            subst (λ w → ⟨ w V.∈ˢ embed F ⟩♯) (same e) (image-member p F pF) ,
            subst (λ w → ⟨ VP.Starts w (embed A) ⟩♯) (same e) (starts-up p starts) })
          (membership G q hq)) ,
        (λ { (hF , starts) → rec¬¬ (q V.∈ˢ embed G)
          (λ { (p , pF , e) → subst (λ w → ⟨ w V.∈ˢ embed G ⟩♯) (same e)
            (image-member p G (snd (law p) (pF , starts-down p (subst (λ w → ⟨ VP.Starts w (embed A) ⟩♯) (sym (same e)) starts)))) })
          (membership F q hF) })
        where
        starts-up : (p : S) → ⟨ Starts p A ⟩♯ → ⟨ VP.Starts (embed p) (embed A) ⟩♯
        starts-up p = map¬¬ (λ { (x , rest) → embed x , map¬¬ (λ { (y , pair , hx) → embed y , kpair-up p x y pair , image-member x A hx }) rest })
        starts-down : (p : S) → ⟨ VP.Starts (embed p) (embed A) ⟩♯ → ⟨ Starts p A ⟩♯
        starts-down p = rec¬¬ (Starts p A)
          (λ { (x′ , rest) → rec¬¬ (Starts p A)
            (λ { (y′ , pair , hx′) → map¬¬
              (λ { (a , rest′) → a , map¬¬ (λ { (c , ax , cy , old) → c , old ,
                member-down a A (subst (λ w → ⟨ w V.∈ˢ embed A ⟩♯) (sym (same ax)) hx′) }) rest′ })
              (kpair-reflect p x′ y′ pair) })
            rest })

      collapse-up : (X W c : S) → ⟨ Collapse X W c ⟩♯ → ⟨ VT.Collapse (embed X) (embed W) (embed c) ⟩♯
      collapse-up X W c (bounded , coverage , steps) = bounded′ , coverage′ , steps′
        where
        bounded′ : ⟨ Forcing.OrderTypeSyntax.Bounded Reflection.𝒱 (embed X) (embed c) ⟩♯
        bounded′ p′ hp′ = rec¬¬ (Pair p′) (λ { (p , hp , e) → at p hp e }) (membership c p′ hp′)
          where
          Pair : V.S → Ω♯ (ℓ-suc ℓ)
          Pair q = ∃̄[ x ∶ V.S ] ∃̄[ t ∶ V.S ] (x V.∈ˢ embed X) ∧̃ VC.KPair q x t
          lifted : (p : S) → ⟨ ∃̄[ x ∶ S ] ∃̄[ t ∶ S ] (x ∈ˢ X) ∧̃ KPair p x t ⟩♯ → ⟨ Pair (embed p) ⟩♯
          lifted p = map¬¬ (λ { (x , rest) → embed x , map¬¬ (λ { (t , hx , pair) → embed t , image-member x X hx , kpair-up p x t pair }) rest })
          at : (p : S) → ⟨ p ∈ˢ c ⟩♯ → ⟨ embed p V.≈ˢ p′ ⟩♯ → ⟨ Pair p′ ⟩♯
          at p hp e = subst (λ w → ⟨ Pair w ⟩♯) (same e) (lifted p (bounded p hp))
        coverage′ : ⟨ Forcing.RecursionSyntax.Coverage Reflection.𝒱 (embed c) (embed X) ⟩♯
        coverage′ x′ hx′ = rec¬¬ (Value x′) (λ { (x , hx , e) → at x hx e }) (membership X x′ hx′)
          where
          Value : V.S → Ω♯ (ℓ-suc ℓ)
          Value u = ∃̄[ s ∶ V.S ] VC.Entry u s (embed c)
          lifted : (x : S) → ⟨ ∃̄[ s ∶ S ] Entry x s c ⟩♯ → ⟨ Value (embed x) ⟩♯
          lifted x = map¬¬ (λ { (s , entry) → embed s , entry-up x s c entry })
          at : (x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ embed x V.≈ˢ x′ ⟩♯ → ⟨ Value x′ ⟩♯
          at x hx e = subst (λ w → ⟨ Value w ⟩♯) (same e) (lifted x (coverage x hx))
        body-up : (x z : S) → ⟨ Forcing.OrderTypeSyntax.Body 𝒮 X W c x z ⟩♯ → ⟨ VT.Body (embed X) (embed W) (embed c) (embed x) (embed z) ⟩♯
        body-up x z = map¬¬ (λ { (y , hy , before , entry) → embed y , image-member y X hy , entry-up y x W before , entry-up y z c entry })
        body-down : (x : S) (z′ : V.S) → ⟨ VT.Body (embed X) (embed W) (embed c) (embed x) z′ ⟩♯
          → ⟨ ∃̄[ z ∶ S ] (embed z V.≈ˢ z′) ∧̃ Forcing.OrderTypeSyntax.Body 𝒮 X W c x z ⟩♯
        body-down x z′ = rec¬¬ target
          (λ { (y′ , hy′ , before , entry) → rec¬¬ target
            (λ { (y , hy , ey) → rec¬¬ target
              (λ { (y₁ , rest) → map¬¬
                (λ { (z , ey₁ , ez , old) → let path = Ground.injective y₁ y (same ey₁ ∙ sym (same ey)) in
                  z , ez , ∣ y , hy , entry-down y x W (subst (λ w → ⟨ VC.Entry w (embed x) (embed W) ⟩♯) (sym (same ey)) before) ,
                    subst (λ w → ⟨ Entry w z c ⟩♯) path old ∣¬¬ })
                rest })
              (entry-reflect y′ z′ c entry) })
            (membership X y′ hy′) })
          where
          target : Ω♯ (ℓ-suc ℓ)
          target = ∃̄[ z ∶ S ] (embed z V.≈ˢ z′) ∧̃ Forcing.OrderTypeSyntax.Body 𝒮 X W c x z
        steps′ : ⟨ Forcing.OrderTypeSyntax.Steps Reflection.𝒱 (embed X) (embed W) (embed c) ⟩♯
        steps′ x′ t′ entry = rec¬¬ Goal
          (λ { (x , rest) → rec¬¬ Goal
            (λ { (t , ex , et , old) → subst (λ w → ⟨ Goal′ w t′ ⟩♯) (same ex) (subst (λ w → ⟨ Goal′ (embed x) w ⟩♯) (same et) (at x t old)) })
            rest })
          (entry-reflect x′ t′ c entry)
          where
          Goal′ : V.S → V.S → Ω♯ (ℓ-suc ℓ)
          Goal′ u w = ∀̃[ z′ ∶ V.S ] ((z′ V.∈ˢ w) ⇒̃ VT.Body (embed X) (embed W) (embed c) u z′)
            ∧̃ (VT.Body (embed X) (embed W) (embed c) u z′ ⇒̃ (z′ V.∈ˢ w))
          Goal : Ω♯ (ℓ-suc ℓ)
          Goal = Goal′ x′ t′
          at : (x t : S) → ⟨ Entry x t c ⟩♯ → ⟨ Goal′ (embed x) (embed t) ⟩♯
          at x t old z′ =
            (λ hz′ → rec¬¬ (VT.Body (embed X) (embed W) (embed c) (embed x) z′)
              (λ { (z , hz , e) → subst (λ w → ⟨ VT.Body (embed X) (embed W) (embed c) (embed x) w ⟩♯) (same e)
                (body-up x z (fst (steps x t old z) hz)) })
              (membership t z′ hz′)) ,
            (λ body → rec¬¬ (z′ V.∈ˢ embed t)
              (λ { (z , e , old′) → subst (λ w → ⟨ w V.∈ˢ embed t ⟩♯) (same e) (image-member z t (snd (steps x t old z) old′)) })
              (body-down x z′ body))


      module AtHierarchy (θ : S) (ordinal : ⟨ Ordinal θ ⟩♯) (F : S)
        (stages : ⟨ Hierarchy.OnOrdinal.Stages θ ordinal F ⟩♯)
        (limit : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ Naturals.successor β ∈ˢ θ ⟩♯) where

        private module Levels = Hierarchy.OnOrdinal.AtLimit θ ordinal F stages limit using ( InV; whole; whole-reading; subset; union-in; cartesian-in )
        open Levels using ( InV; whole )

        N : V.S
        N = embed whole

        in-N : (y : S) → ⟨ InV y ⟩♯ → ⟨ embed y V.∈ˢ N ⟩♯
        in-N y inside = image-member y whole (subst ⟨_⟩♯ (sym (Levels.whole-reading y)) inside)

        from-N : (v : V.S) → ⟨ v V.∈ˢ N ⟩♯ → ⟨ ∃̄[ y ∶ S ] InV y ∧̃ (embed y V.≈ˢ v) ⟩♯
        from-N v hv = map¬¬ (λ { (y , hy , e) → y , subst ⟨_⟩♯ (Levels.whole-reading y) hy , e }) (membership whole v hv)

        private
          carrier-in : (f : S) → ⟨ InV f ⟩♯ → ⟨ InV (Ops.carrier f) ⟩♯
          carrier-in f hf = Levels.union-in _ (Levels.union-in f hf)

          produce : (P : V.S → Ω♯ (ℓ-suc ℓ)) (y : S) → ⟨ InV y ⟩♯ → ⟨ P (embed y) ⟩♯ → ⟨ ∃̄[ Y ∶ V.S ] (Y V.∈ˢ N) ∧̃ P Y ⟩♯
          produce P y inside holds = ∣ embed y , in-N y inside , holds ∣¬¬

        private
          from-two : (P : V.S → V.S → Ω♯ (ℓ-suc ℓ)) (F′ X′ : V.S) → ⟨ F′ V.∈ˢ N ⟩♯ → ⟨ X′ V.∈ˢ N ⟩♯
            → ((f x : S) → ⟨ InV f ⟩♯ → ⟨ InV x ⟩♯ → ⟨ P (embed f) (embed x) ⟩♯) → ⟨ P F′ X′ ⟩♯
          from-two P F′ X′ hF hX build = rec¬¬ (P F′ X′)
            (λ { (f , hf , ef) → rec¬¬ (P F′ X′)
              (λ { (x , hx , ex) → subst (λ w → ⟨ P w X′ ⟩♯) (same ef) (subst (λ w → ⟨ P (embed f) w ⟩♯) (same ex) (build f x hf hx)) })
              (from-N X′ hX) })
            (from-N F′ hF)

          from-one : (P : V.S → Ω♯ (ℓ-suc ℓ)) (F′ : V.S) → ⟨ F′ V.∈ˢ N ⟩♯
            → ((f : S) → ⟨ InV f ⟩♯ → ⟨ P (embed f) ⟩♯) → ⟨ P F′ ⟩♯
          from-one P F′ hF build = rec¬¬ (P F′)
            (λ { (f , hf , ef) → subst (λ w → ⟨ P w ⟩♯) (same ef) (build f hf) })
            (from-N F′ hF)

        images : ⟨ VR.ImageClosed N ⟩♯
        images F′ X′ hF hX = from-two (λ F″ X″ → ∃̄[ Y ∶ V.S ] (Y V.∈ˢ N) ∧̃ VR.Image F″ X″ Y) F′ X′ hF hX
          (λ f x hf hx → produce (VR.Image (embed f) (embed x)) (Ops.image f x)
            (Levels.subset (Ops.carrier f) (Ops.image f x) (carrier-in f hf) (Ops.image-below f x))
            (image-up f x (Ops.image f x) (Ops.image-law f x)))

        converses : ⟨ VR.ConverseClosed N ⟩♯
        converses F′ hF = from-one (λ F″ → ∃̄[ G ∶ V.S ] (G V.∈ˢ N) ∧̃ VR.Converse F″ G) F′ hF
          (λ f hf → produce (VR.Converse (embed f)) (Ops.converse f)
            (Levels.subset _ (Ops.converse f) (Levels.cartesian-in _ _ (carrier-in f hf) (carrier-in f hf)) (Ops.converse-below f))
            (converse-up f (Ops.converse f) (Ops.converse-law f)))

        composites : ⟨ VR.CompositeClosed N ⟩♯
        composites F′ G′ hF hG = from-two (λ F″ G″ → ∃̄[ H ∶ V.S ] (H V.∈ˢ N) ∧̃ VR.Composite F″ G″ H) F′ G′ hF hG
          (λ f g hf hg → produce (VR.Composite (embed f) (embed g)) (Ops.composite f g)
            (Levels.subset _ (Ops.composite f g) (Levels.cartesian-in _ _ (carrier-in f hf) (carrier-in g hg)) (Ops.composite-below f g))
            (composite-up f g (Ops.composite f g) (Ops.composite-law f g)))

        memberships : ⟨ VR.MembershipClosed N ⟩♯
        memberships C′ hC = from-one (λ C″ → ∃̄[ E ∶ V.S ] (E V.∈ˢ N) ∧̃ VR.MembershipOn C″ E) C′ hC
          (λ c hc → produce (VR.MembershipOn (embed c)) (Ops.membership c)
            (Levels.subset _ (Ops.membership c) (Levels.cartesian-in c c hc hc) (Ops.membership-below c))
            (membership-up c (Ops.membership c) (Ops.membership-law c)))

        intersections : ⟨ VP.IntersectionClosed N ⟩♯
        intersections A′ C′ hA hC = from-two (λ A″ C″ → ∃̄[ D ∶ V.S ] (D V.∈ˢ N) ∧̃ VP.Intersection A″ C″ D) A′ C′ hA hC
          (λ a c ha hc → produce (VP.Intersection (embed a) (embed c)) (Ops.meet a c)
            (Levels.subset a (Ops.meet a c) ha (Ops.meet-below a c))
            (meet-up a c (Ops.meet a c) (Ops.meet-law a c)))

        restrictions : ⟨ VP.RestrictionClosed N ⟩♯
        restrictions F′ A′ hF hA = from-two (λ F″ A″ → ∃̄[ G ∶ V.S ] (G V.∈ˢ N) ∧̃ VP.Restriction F″ A″ G) F′ A′ hF hA
          (λ f a hf ha → produce (VP.Restriction (embed f) (embed a)) (Ops.restriction f a)
            (Levels.subset f (Ops.restriction f a) hf (Ops.restriction-below f a))
            (restriction-up f a (Ops.restriction f a) (Ops.restriction-law f a)))
