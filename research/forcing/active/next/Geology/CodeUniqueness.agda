{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.CodeUniqueness {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; kPairAt )
open import Forcing.OrdinalPairSyntax 𝒮 using ( CanonicalLess; canonicalAt )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse; Body )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Geology.Codes 𝒮 using ( Mark; DecodeStep; DecodingGraph; CanonicalOn; Codes )
open import Geology.Relations 𝒮 using ( module Orders )
import FOL.ZFModel
import Forcing.OrdinaryOperations
import Forcing.ProductBounds
import Forcing.CanonicalPairOrder
import Forcing.WellOrderCollapse
import Forcing.PairProperties
import Geology.Codes
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  canonicalSchema : Formula S 1
  canonicalSchema = ∃̇ (∃̇ (kPairAt (suc (suc zero)) (suc zero) zero ∧̇ canonicalAt (suc zero) zero))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasSeparation )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model describes using ( cartesian; cartesian-reading )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  private module PairOrders = Forcing.CanonicalPairOrder.FromZFC 𝒮 model describes using ( module OnOrdinal )
  private module Collapses = Forcing.WellOrderCollapse.FromZFC 𝒮 model describes using ( module On )
  private module Decoding = Geology.Codes.FromZFC 𝒮 model describes using ( module OnOrdinal )

  private
    absurd : {A : Type ℓ} → ⟨ ⊥̃ {ℓ} ⟩♯ → A
    absurd = ⊥*-rec

  canonical-order : (κ P Wc : S) → ⟨ Ordinal κ ⟩♯ → ⟨ CanonicalOn κ P Wc ⟩♯ → ⟨ WellOrder P Wc ⟩♯
  canonical-order κ P Wc ordinal (cartesian , _ , entries) =
    Orders.well-order-subset Order.carrier Order.relation P Wc Order.well-order
      (λ q hq → subst ⟨_⟩♯ (sym (Order.carrier-reading q)) (fst (cartesian q) hq)) same
    where
    module Order = PairOrders.OnOrdinal κ ordinal using ( carrier; carrier-reading; relation; relation-reading; well-order )
    inP : (q : S) → ⟨ q ∈ˢ Order.carrier ⟩♯ → ⟨ q ∈ˢ P ⟩♯
    inP q hq = snd (cartesian q) (subst ⟨_⟩♯ (Order.carrier-reading q) hq)
    same : (x y : S) → ⟨ x ∈ˢ P ⟩♯ → ⟨ y ∈ˢ P ⟩♯ → Entry x y Wc ≡ Entry x y Order.relation
    same x y hx hy = Ω♯≡
      (λ entry → let (_ , _ , less) = fst (entries x y) entry in subst ⟨_⟩♯ (sym (Order.relation-reading x y))
        (subst ⟨_⟩♯ (sym (Order.carrier-reading x)) (fst (cartesian x) hx) ,
         subst ⟨_⟩♯ (sym (Order.carrier-reading y)) (fst (cartesian y) hy) , less))
      (λ entry → let (cx , cy , less) = subst ⟨_⟩♯ (Order.relation-reading x y) entry in
        snd (entries x y) (inP x cx , inP y cy , less))

  collapse-congr : (P P′ W W′ c : S) → ((q : S) → (q ∈ˢ P) ≡ (q ∈ˢ P′))
    → ((x y : S) → ⟨ x ∈ˢ P ⟩♯ → ⟨ y ∈ˢ P ⟩♯ → Entry x y W ≡ Entry x y W′)
    → ⟨ Collapse P′ W′ c ⟩♯ → ⟨ Collapse P W c ⟩♯
  collapse-congr P P′ W W′ c members entries (bounded , coverage , steps) =
    (λ p hp → map¬¬ (λ { (x , rest) → x , map¬¬ (λ { (t , hx , pair) → t , subst ⟨_⟩♯ (sym (members x)) hx , pair }) rest }) (bounded p hp)) ,
    (λ x hx → coverage x (subst ⟨_⟩♯ (members x) hx)) ,
    λ x t entry z → (λ hz → body-back x z (domain x t entry) (fst (steps x t entry z) hz)) ,
      (λ body → snd (steps x t entry z) (body-forward x z (domain x t entry) body))
    where
    module Pairs = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( kPair-injective )
    domain : (x t : S) → ⟨ Entry x t c ⟩♯ → ⟨ x ∈ˢ P ⟩♯
    domain x t = rec¬¬ (x ∈ˢ P)
      (λ { (p , hp , pair) → rec¬¬ (x ∈ˢ P)
        (λ { (x′ , rest) → rec¬¬ (x ∈ˢ P)
          (λ { (t′ , hx′ , pair′) → subst (λ w → ⟨ w ∈ˢ P ⟩♯)
            (fst (Pairs.kPair-injective p x′ t′ x t pair′ pair)) (subst ⟨_⟩♯ (sym (members x′)) hx′) })
          rest })
        (bounded p hp) })
    body-back : (x z : S) → ⟨ x ∈ˢ P ⟩♯ → ⟨ Body P′ W′ c x z ⟩♯ → ⟨ Body P W c x z ⟩♯
    body-back x z hx = map¬¬ (λ { (y , hy , before , entry) →
      y , subst ⟨_⟩♯ (sym (members y)) hy , subst ⟨_⟩♯ (sym (entries y x (subst ⟨_⟩♯ (sym (members y)) hy) hx)) before , entry })
    body-forward : (x z : S) → ⟨ x ∈ˢ P ⟩♯ → ⟨ Body P W c x z ⟩♯ → ⟨ Body P′ W′ c x z ⟩♯
    body-forward x z hx = map¬¬ (λ { (y , hy , before , entry) →
      y , subst ⟨_⟩♯ (members y) hy , subst ⟨_⟩♯ (entries y x hy hx) before , entry })

  decoding-congr : (κ c c′ A G : S) → ((γ β : S) → ⟨ Mark c′ A γ β ⟩♯ → ⟨ Mark c A γ β ⟩♯)
    → ((γ β : S) → ⟨ Mark c A γ β ⟩♯ → ⟨ Mark c′ A γ β ⟩♯)
    → ⟨ DecodingGraph κ c′ A G ⟩♯ → ⟨ DecodingGraph κ c A G ⟩♯
  decoding-congr κ c c′ A G back forth (pairs , coverage , steps) = pairs , coverage ,
    λ β v entry w → (λ hw → map¬¬ (λ { (γ , hγ , mark , e) → γ , hγ , back γ β mark , e }) (fst (steps β v entry w) hw)) ,
      (λ found → snd (steps β v entry w) (map¬¬ (λ { (γ , hγ , mark , e) → γ , hγ , forth γ β mark , e }) found))

  codes-agree : (A κ x y P Wc c G β₀ P′ Wc′ c′ G′ : S) → ⟨ Ordinal κ ⟩♯
    → ⟨ CanonicalOn κ P Wc ⟩♯ → ⟨ Collapse P Wc c ⟩♯ → ⟨ DecodingGraph κ c A G ⟩♯ → ⟨ β₀ ∈ˢ κ ⟩♯ → ⟨ Entry β₀ x G ⟩♯
    → ⟨ CanonicalOn κ P′ Wc′ ⟩♯ → ⟨ Collapse P′ Wc′ c′ ⟩♯ → ⟨ DecodingGraph κ c′ A G′ ⟩♯ → ⟨ Entry β₀ y G′ ⟩♯
    → x ≡ y
  codes-agree A κ x y P Wc c G β₀ P′ Wc′ c′ G′ ordinal canon collapse graph hβ ex canon′ collapse′ graph′ ey =
    Decoding.OnOrdinal.decode-unique κ c A ordinal G G′ graph
      (decoding-congr κ c c′ A G′ (mark-move c′ c back) (mark-move c c′ forth) graph′) β₀ x y hβ ex ey
    where
    order : ⟨ WellOrder P Wc ⟩♯
    order = canonical-order κ P Wc ordinal canon
    members : (q : S) → (q ∈ˢ P) ≡ (q ∈ˢ P′)
    members q = Ω♯≡ (λ hq → snd (fst canon′ q) (fst (fst canon q) hq)) (λ hq → snd (fst canon q) (fst (fst canon′ q) hq))
    entries : (u v : S) → ⟨ u ∈ˢ P ⟩♯ → ⟨ v ∈ˢ P ⟩♯ → Entry u v Wc ≡ Entry u v Wc′
    entries u v hu hv = Ω♯≡
      (λ e → let (_ , _ , less) = fst (snd (snd canon) u v) e in
        snd (snd (snd canon′) u v) (subst ⟨_⟩♯ (members u) hu , subst ⟨_⟩♯ (members v) hv , less))
      (λ e → let (_ , _ , less) = fst (snd (snd canon′) u v) e in snd (snd (snd canon) u v) (hu , hv , less))
    collapse″ : ⟨ Collapse P Wc c′ ⟩♯
    collapse″ = collapse-congr P P′ Wc Wc′ c′ members entries collapse′
    module Unique = Collapses.On P Wc order using ( collapse-unique )
    domain : (F : S) → ⟨ Collapse P Wc F ⟩♯ → (q n : S) → ⟨ Entry q n F ⟩♯ → ⟨ q ∈ˢ P ⟩♯
    domain F (bounded , _) q n = rec¬¬ (q ∈ˢ P)
      (λ { (p , hp , pair) → rec¬¬ (q ∈ˢ P)
        (λ { (x′ , rest) → rec¬¬ (q ∈ˢ P)
          (λ { (t′ , hx′ , pair′) → subst (λ w → ⟨ w ∈ˢ P ⟩♯)
            (fst (Pairs.kPair-injective p x′ t′ q n pair′ pair)) hx′ })
          rest })
        (bounded p hp) })
      where
      module Pairs = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( kPair-injective )
    move : (F F′ : S) → ⟨ Collapse P Wc F ⟩♯ → ⟨ Collapse P Wc F′ ⟩♯ → (q n : S) → ⟨ Entry q n F ⟩♯ → ⟨ Entry q n F′ ⟩♯
    move F F′ col col′ q n e = rec¬¬ (Entry q n F′)
      (λ { (n′ , e′) → subst (λ w → ⟨ Entry q w F′ ⟩♯) (sym (Unique.collapse-unique F F′ q n n′ col col′ e e′)) e′ })
      (fst (snd col′) q (domain F col q n e))
    forth : (q n : S) → ⟨ Entry q n c ⟩♯ → ⟨ Entry q n c′ ⟩♯
    forth = move c c′ collapse collapse″
    back : (q n : S) → ⟨ Entry q n c′ ⟩♯ → ⟨ Entry q n c ⟩♯
    back = move c′ c collapse″ collapse
    mark-move : (d d′ : S) → ((q n : S) → ⟨ Entry q n d ⟩♯ → ⟨ Entry q n d′ ⟩♯) → (γ β : S) → ⟨ Mark d A γ β ⟩♯ → ⟨ Mark d′ A γ β ⟩♯
    mark-move d d′ f γ β = map¬¬ (λ { (q , rest) → q , map¬¬ (λ { (n , pair , e , hn) → n , pair , f q n e , hn }) rest })

  canonical : S → S
  canonical κ = FOL.ZFModel.℩ 𝒮 stableTruth (Sets.hasSeparation (Products.cartesian (Products.cartesian κ κ) (Products.cartesian κ κ)) canonicalSchema)

  canonical-on : (κ : S) → ⟨ CanonicalOn κ (Products.cartesian κ κ) (canonical κ) ⟩♯
  canonical-on κ = (λ q → subst ⟨_⟩♯ (Products.cartesian-reading κ κ q) , subst ⟨_⟩♯ (sym (Products.cartesian-reading κ κ q))) ,
    (λ r hr → body r hr) , λ p q → out p q , into p q
    where
    P = Products.cartesian κ κ
    supplier = Sets.hasSeparation (Products.cartesian P P) canonicalSchema
    reading : (r : S) → (r ∈ˢ canonical κ) ≡ ((r ∈ˢ Products.cartesian P P) ∧̃ (∃̄[ p ∶ S ] ∃̄[ q ∶ S ] KPair r p q ∧̃ CanonicalLess p q))
    reading r = FOL.ZFModel.℩-spec 𝒮 stableTruth supplier r
    body : (r : S) → ⟨ r ∈ˢ canonical κ ⟩♯ → ⟨ ∃̄[ p ∶ S ] ∃̄[ q ∶ S ] KPair r p q ⟩♯
    body r hr = map¬¬ (λ { (p , rest) → p , map¬¬ (λ { (q , pair , _) → q , pair }) rest }) (snd (subst ⟨_⟩♯ (reading r) hr))
    out : (p q : S) → ⟨ Entry p q (canonical κ) ⟩♯ → ⟨ (p ∈ˢ P) ∧̃ ((q ∈ˢ P) ∧̃ CanonicalLess p q) ⟩♯
    out p q = rec¬¬ ((p ∈ˢ P) ∧̃ ((q ∈ˢ P) ∧̃ CanonicalLess p q))
      (λ { (r , hr , pair) → let (product , less) = subst ⟨_⟩♯ (reading r) hr in
        rec¬¬ ((p ∈ˢ P) ∧̃ ((q ∈ˢ P) ∧̃ CanonicalLess p q))
          (λ { (u , hu , rest) → rec¬¬ ((p ∈ˢ P) ∧̃ ((q ∈ˢ P) ∧̃ CanonicalLess p q))
            (λ { (v , hv , pairUV) → rec¬¬ ((p ∈ˢ P) ∧̃ ((q ∈ˢ P) ∧̃ CanonicalLess p q))
              (λ { (p′ , rest′) → rec¬¬ ((p ∈ˢ P) ∧̃ ((q ∈ˢ P) ∧̃ CanonicalLess p q))
                (λ { (q′ , pair′ , less′) →
                  let first = Equality.kPair-injective r u v p q pairUV pair
                      second = Equality.kPair-injective r p′ q′ p q pair′ pair
                  in subst (λ w → ⟨ w ∈ˢ P ⟩♯) (fst first) hu , subst (λ w → ⟨ w ∈ˢ P ⟩♯) (snd first) hv ,
                     subst (λ w → ⟨ CanonicalLess p w ⟩♯) (snd second) (subst (λ w → ⟨ CanonicalLess w q′ ⟩♯) (fst second) less′) })
                rest′ })
              less })
            rest })
          (subst ⟨_⟩♯ (Products.cartesian-reading P P r) product) })
    into : (p q : S) → ⟨ (p ∈ˢ P) ∧̃ ((q ∈ˢ P) ∧̃ CanonicalLess p q) ⟩♯ → ⟨ Entry p q (canonical κ) ⟩♯
    into p q (hp , hq , less) = ∣ Pairing.ordered p q ,
      subst ⟨_⟩♯ (sym (reading (Pairing.ordered p q)))
        (subst ⟨_⟩♯ (sym (Products.cartesian-reading P P (Pairing.ordered p q))) ∣ p , hp , ∣ q , hq , Pairing.ordered-pair p q ∣¬¬ ∣¬¬ ,
         ∣ p , ∣ q , Pairing.ordered-pair p q , less ∣¬¬ ∣¬¬) ,
      Pairing.ordered-pair p q ∣¬¬

  code-witnesses : (A κ : S) → ⟨ Ordinal κ ⟩♯
    → ⟨ ∃̄[ c ∶ S ] ∃̄[ G ∶ S ] Collapse (Products.cartesian κ κ) (canonical κ) c ∧̃ DecodingGraph κ c A G ⟩♯
  code-witnesses A κ ordinal = rec¬¬ target
    (λ { (γ , _ , collapsed) → rec¬¬ target
      (λ { (c , collapse , _) → map¬¬ (λ { (G , graph) → c , ∣ G , collapse , graph ∣¬¬ })
        (Decoding.OnOrdinal.decode-exists κ c A ordinal) })
      collapsed })
    (Collapses.On.hasOrderType (Products.cartesian κ κ) (canonical κ)
      (canonical-order κ (Products.cartesian κ κ) (canonical κ) ordinal (canonical-on κ)))
    where
    target = ∃̄[ c ∶ S ] ∃̄[ G ∶ S ] Collapse (Products.cartesian κ κ) (canonical κ) c ∧̃ DecodingGraph κ c A G
