{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.Regularity {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; binary; binary-reading; unary; unary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Function; Injection; CardinalLE )
open import Forcing.CardinalSyntax 𝒮 using ( Cardinal )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Geology.PairProperties 𝒮 using ( Small )
open import Geology.SimultaneousCover 𝒮
  using ( Covered; FunctionalBelow; SmallBelow; Cofinal; UnionSmall; UnionBounded; Regular )
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryOperations
import Forcing.OrdinaryCardinals
import Forcing.OrdinaryFinite
import Forcing.OrdinalSubsetCases
import Forcing.SetFunctions
import Forcing.Uniformization
import Forcing.SurjectionBounds
import Forcing.UnionBounds
import Geology.Hessenberg
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two

  valueSchema : Formula S 3
  valueSchema = ∃̇∈ (var two) (entryAt zero one two)

  indexSchema : Formula S 3
  indexSchema = entryAt one zero two

  hitSchema : Formula S 3
  hitSchema = ∃̇ (entryAt two zero three ∧̇ (var one ∈̇ var zero))

  memberSchema : Formula S 2
  memberSchema = var zero ∈̇ var one

Hit : S → S → S → Ω♯ (ℓ-suc ℓ)
Hit G x ξ = ∃̄[ s ∶ S ] Entry ξ s G ∧̃ (x ∈ˢ s)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( ω; successor; successor-spec; no-self-member )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( trichotomy; member-ordinal; union-ordinal )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasSeparation )
  private module Cardinals = Forcing.OrdinaryCardinals.FromZFC 𝒮 model describes using ( compose-le )
  private module Finite = Forcing.OrdinaryFinite.FromZFC 𝒮 model describes using ( insert; insert-reading; insert-bound )
  private module Cases = Forcing.OrdinalSubsetCases.FromZFC 𝒮 model describes using ( subset-cases )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( inclusion; entry-bounds )
  private module Selection = Forcing.Uniformization.FromZFC 𝒮 model describes using ( uniformize-formula )
  private module Ranges = Forcing.SurjectionBounds.FromZFC 𝒮 model describes using ( range; range-reading; range-bound )
  private module Unions = Forcing.UnionBounds.FromZFC 𝒮 model describes using ( union; union-reading; compressed-union-bound )
  private module Squares = Geology.Hessenberg.FromZFC 𝒮 model describes using ( hessenberg; infinite-limit )
  open Naturals using ( ω; successor )
  open Unions using ( union; union-reading )

  private
    absurd : ∀ {ℓa} {A : Type ℓa} → ⟨ ⊥̃ {ℓ} ⟩♯ → A
    absurd = ⊥*-rec

  module Values (G ζ : S) (functional : ⟨ FunctionalBelow G ζ ⟩♯) where

    private
      supplier = Sets.hasSeparation (Ranges.range G) (unary valueSchema (G ∷ ζ ∷ []))

    values : S
    values = ℩ supplier

    values-reading : (s : S) → (s ∈ˢ values)
      ≡ ((s ∈ˢ Ranges.range G) ∧̃ (∃̄[ ξ ∶ S ] (ξ ∈ˢ ζ) ∧̃ Entry ξ s G))
    values-reading s = ℩-spec supplier s
      ∙ cong ((s ∈ˢ Ranges.range G) ∧̃_) (unary-reading valueSchema (G ∷ ζ ∷ []) s)

    value-in : (ξ s : S) → ⟨ ξ ∈ˢ ζ ⟩♯ → ⟨ Entry ξ s G ⟩♯ → ⟨ s ∈ˢ values ⟩♯
    value-in ξ s hξ entry = subst ⟨_⟩♯ (sym (values-reading s))
      (subst ⟨_⟩♯ (sym (Ranges.range-reading G s)) ∣ ξ , entry ∣¬¬ , ∣ ξ , hξ , entry ∣¬¬)

    value-out : (s : S) → ⟨ s ∈ˢ values ⟩♯ → ⟨ ∃̄[ ξ ∶ S ] (ξ ∈ˢ ζ) ∧̃ Entry ξ s G ⟩♯
    value-out s hs = snd (subst ⟨_⟩♯ (values-reading s) hs)

    indexed : ⟨ CardinalLE values ζ ⟩♯
    indexed = map¬¬
      (λ { (h , function , correct) → h , function , λ s s′ ξ (es , es′) → functional ξ s s′
        (snd (Functions.entry-bounds values ζ h s ξ (fst function) es))
        (back s ξ (correct s ξ es) , back s′ ξ (correct s′ ξ es′)) })
      (Selection.uniformize-formula values ζ (binary indexSchema (G ∷ []))
        (λ s hs → map¬¬ (λ { (ξ , hξ , e) → ξ , hξ ,
          subst ⟨_⟩♯ (sym (binary-reading indexSchema (G ∷ []) s ξ)) e }) (value-out s hs)))
      where
      back : (s ξ : S) → ⟨ (s ∷ ξ ∷ []) ⊨ binary indexSchema (G ∷ []) ⟩♯ → ⟨ Entry ξ s G ⟩♯
      back s ξ = subst ⟨_⟩♯ (binary-reading indexSchema (G ∷ []) s ξ)

  module OnSuccessor (D κ : S) (cardinal : ⟨ Cardinal D ⟩♯) (hκ : ⟨ κ ∈ˢ D ⟩♯) (infinite : ⟨ ω ⊆ˢ κ ⟩♯)
    (below : (β : S) → ⟨ β ∈ˢ D ⟩♯ → ⟨ CardinalLE β κ ⟩♯) where

    private
      ordinal = fst cardinal
      ordinalκ = Ordinals.member-ordinal D κ ordinal hκ
      κD = ordinal-transitive D ordinal κ hκ
      infiniteD : ⟨ ω ⊆ˢ D ⟩♯
      infiniteD n hn = κD n (infinite n hn)

      small-le : (s : S) → ⟨ Small D s ⟩♯ → ⟨ CardinalLE s κ ⟩♯
      small-le s = rec¬¬ (CardinalLE s κ)
        (λ { (γ , rest) → rec¬¬ (CardinalLE s κ)
          (λ { (f , hγ , injection) → Cardinals.compose-le s γ κ ∣ f , injection ∣¬¬ (below γ hγ) }) rest })

      le-small : (s : S) → ⟨ CardinalLE s κ ⟩♯ → ⟨ Small D s ⟩♯
      le-small s = map¬¬ (λ { (f , injection) → κ , ∣ f , hκ , injection ∣¬¬ })

      κ-square = Squares.hessenberg κ ordinalκ infinite
      D-square = Squares.hessenberg D ordinal infiniteD

      union-small : (A : S) → ⟨ CardinalLE A κ ⟩♯ → ((T : S) → ⟨ T ∈ˢ A ⟩♯ → ⟨ CardinalLE T κ ⟩♯)
        → ⟨ CardinalLE (union A) κ ⟩♯
      union-small A indexed small = Unions.compressed-union-bound A κ κ κ indexed small κ-square

      included : (U V : S) → ⟨ U ⊆ˢ V ⟩♯ → ⟨ CardinalLE V κ ⟩♯ → ⟨ CardinalLE U κ ⟩♯
      included U V sub = Cardinals.compose-le U V κ (Functions.inclusion U V sub)

    unions : ⟨ UnionSmall D ⟩♯
    unions ζ G B U hζ functional small smallB covered = le-small U
      (included U (union family) inside (union-small family family-bound members))
      where
      module V = Values G ζ functional
      family = Finite.insert V.values B
      family-bound : ⟨ CardinalLE family κ ⟩♯
      family-bound = Cardinals.compose-le family (successor ζ) κ
        (Finite.insert-bound V.values B ζ V.indexed)
        (below (successor ζ) (Squares.infinite-limit D ζ cardinal infiniteD hζ))
      members : (T : S) → ⟨ T ∈ˢ family ⟩♯ → ⟨ CardinalLE T κ ⟩♯
      members T hT = rec¬¬ (CardinalLE T κ)
        (λ { (inl hv) → rec¬¬ (CardinalLE T κ)
               (λ { (ξ , hξ , entry) → small-le T (small ξ T hξ entry) }) (V.value-out T hv)
           ; (inr same) → subst (λ w → ⟨ CardinalLE w κ ⟩♯) (sym (equality-reflects T B same)) (small-le B smallB) })
        (subst ⟨_⟩♯ (Finite.insert-reading V.values B T) hT)
      inside : ⟨ U ⊆ˢ union family ⟩♯
      inside x hx = rec¬¬ (x ∈ˢ union family)
        (λ { (inl hB) → subst ⟨_⟩♯ (sym (union-reading family x))
               ∣ B , subst ⟨_⟩♯ (sym (Finite.insert-reading V.values B B)) ∣ inr (equality-realizes B B refl) ∣¬¬ , hB ∣¬¬
           ; (inr hit) → rec¬¬ (x ∈ˢ union family)
             (λ { (ξ , hξ , rest) → rec¬¬ (x ∈ˢ union family)
               (λ { (s , entry , xs) → subst ⟨_⟩♯ (sym (union-reading family x))
                 ∣ s , subst ⟨_⟩♯ (sym (Finite.insert-reading V.values B s)) ∣ inl (V.value-in ξ s hξ entry) ∣¬¬ , xs ∣¬¬ })
               rest })
             hit })
        (covered x hx)

    bounded : ⟨ UnionBounded D ⟩♯
    bounded G U functional small covered = Cardinals.compose-le U (union V.values) D
      (Functions.inclusion U (union V.values) inside)
      (Unions.compressed-union-bound V.values D D D V.indexed members D-square)
      where
      module V = Values G D functional
      members : (T : S) → ⟨ T ∈ˢ V.values ⟩♯ → ⟨ CardinalLE T D ⟩♯
      members T hT = rec¬¬ (CardinalLE T D)
        (λ { (ξ , hξ , entry) → Cardinals.compose-le T κ D (small-le T (small ξ T hξ entry))
          (Functions.inclusion κ D κD) })
        (V.value-out T hT)
      inside : ⟨ U ⊆ˢ union V.values ⟩♯
      inside x hx = rec¬¬ (x ∈ˢ union V.values)
        (λ { (ξ , hξ , rest) → rec¬¬ (x ∈ˢ union V.values)
          (λ { (s , entry , xs) → subst ⟨_⟩♯ (sym (union-reading V.values x)) ∣ s , V.value-in ξ s hξ entry , xs ∣¬¬ })
          rest })
        (covered x hx)

    cofinal : ⟨ Cofinal D ⟩♯
    cofinal C G Y smallC covered = rec¬¬ (¬¬♯ _)
      (λ { (h , function , correct) → Chosen.result h function correct })
      (Selection.uniformize-formula C′ D (binary hitSchema (G ∷ []))
        (λ x hx → let (xC , xY) = C′-out x hx in map¬¬
          (λ { (ξ , hξ , hit) → ξ , hξ , subst ⟨_⟩♯ (sym (binary-reading hitSchema (G ∷ []) x ξ)) hit })
          (covered x xC xY)))
      where
      supplier = Sets.hasSeparation C (unary memberSchema (Y ∷ []))
      C′ = ℩ supplier
      C′-reading : (x : S) → (x ∈ˢ C′) ≡ ((x ∈ˢ C) ∧̃ (x ∈ˢ Y))
      C′-reading x = ℩-spec supplier x ∙ cong ((x ∈ˢ C) ∧̃_) (unary-reading memberSchema (Y ∷ []) x)
      C′-out : (x : S) → ⟨ x ∈ˢ C′ ⟩♯ → ⟨ (x ∈ˢ C) ∧̃ (x ∈ˢ Y) ⟩♯
      C′-out x = subst ⟨_⟩♯ (C′-reading x)

      module Chosen (h : S) (function : ⟨ Function C′ D h ⟩♯)
        (correct : ⟨ ∀̃[ x ∶ S ] ∀̃[ ξ ∶ S ] Entry x ξ h ⇒̃ ((x ∷ ξ ∷ []) ⊨ binary hitSchema (G ∷ [])) ⟩♯) where

        R = Ranges.range h
        σ = union R

        R-below : (ξ : S) → ⟨ ξ ∈ˢ R ⟩♯ → ⟨ ξ ∈ˢ D ⟩♯
        R-below ξ hξ = rec¬¬ (ξ ∈ˢ D)
          (λ { (x , entry) → snd (Functions.entry-bounds C′ D h x ξ (fst function) entry) })
          (subst ⟨_⟩♯ (Ranges.range-reading h ξ) hξ)

        σ-ordinal : ⟨ Ordinal σ ⟩♯
        σ-ordinal = Ordinals.union-ordinal R (λ ξ hξ → Ordinals.member-ordinal D ξ ordinal (R-below ξ hξ))

        σ-size : ⟨ CardinalLE σ κ ⟩♯
        σ-size = union-small R
          (Cardinals.compose-le R C′ κ (Ranges.range-bound C′ D h function)
            (included C′ C (λ x hx → fst (C′-out x hx)) (small-le C smallC)))
          (λ ξ hξ → below ξ (R-below ξ hξ))

        σ-below : ⟨ σ ∈ˢ D ⟩♯
        σ-below = rec¬¬ (σ ∈ˢ D)
          (λ { (inl same) → absurd (snd cardinal κ hκ
                 (subst (λ w → ⟨ CardinalLE w κ ⟩♯) (equality-reflects σ D same) σ-size))
             ; (inr rest) → rec¬¬ (σ ∈ˢ D)
               (λ { (inl hσ) → hσ
                  ; (inr above) → rec¬¬ (σ ∈ˢ D)
                    (λ { (ξ , hξ , Dξ) → absurd (Naturals.no-self-member D
                      (ordinal-transitive D ordinal ξ (R-below ξ hξ) D Dξ)) })
                    (subst ⟨_⟩♯ (union-reading R D) above) })
               rest })
          (Ordinals.trichotomy σ D σ-ordinal ordinal)

        ζ = successor σ

        result : ⟨ ∃̄[ ζ ∶ S ] (ζ ∈ˢ D) ∧̃ (∀̃[ x ∶ S ] (x ∈ˢ C) ⇒̃ ((x ∈ˢ Y) ⇒̃ Covered G ζ x)) ⟩♯
        result = ∣ ζ , Squares.infinite-limit D σ cardinal infiniteD σ-below ,
          (λ x xC xY → rec¬¬ (¬¬♯ _)
            (λ { (ξ , entry) → let
                hξ = Ranges.range-reading h ξ
                ξR = subst ⟨_⟩♯ (sym hξ) ∣ x , entry ∣¬¬
                ordinalξ = Ordinals.member-ordinal D ξ ordinal (R-below ξ ξR)
                ξσ : ⟨ ξ ⊆ˢ σ ⟩♯
                ξσ y hy = subst ⟨_⟩♯ (sym (union-reading R y)) ∣ ξ , ξR , hy ∣¬¬
                ξζ = subst ⟨_⟩♯ (sym (Naturals.successor-spec σ ξ))
                  (map¬¬ (λ { (inl same) → inr same ; (inr below′) → inl below′ })
                    (Cases.subset-cases ξ σ ordinalξ σ-ordinal ξσ))
              in ∣ ξ , ξζ , subst ⟨_⟩♯ (binary-reading hitSchema (G ∷ []) x ξ) (correct x ξ entry) ∣¬¬ })
            (fst (snd function) x (subst ⟨_⟩♯ (sym (C′-reading x)) (xC , xY)))) ∣¬¬

  regular : (D κ : S) → ⟨ Cardinal D ⟩♯ → ⟨ κ ∈ˢ D ⟩♯ → ⟨ ω ⊆ˢ κ ⟩♯
    → ((β : S) → ⟨ β ∈ˢ D ⟩♯ → ⟨ CardinalLE β κ ⟩♯) → Regular D
  regular D κ cardinal hκ infinite below = record
    { ordinal = fst cardinal
    ; cofinal = Successor.cofinal
    ; unions = Successor.unions
    ; bounded = Successor.bounded }
    where
    module Successor = OnSuccessor D κ cardinal hκ infinite below
