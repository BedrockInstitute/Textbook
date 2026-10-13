{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K11.LGeneric {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯ )
import K11.LCountableTransitive
import K11.LGroundOperations
import K11.GenericBridge
import Forcing.ConditionOrder
import Forcing.Generic
import Forcing.GroundEmbedding
import K11.LGroundTheory
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.HartogsSyntax

module Ground = K11.LCountableTransitive {ℓ} ds Ω♯r using ( Carrier; structure; describes; describesHost; enumeration; covers )

private module Operations = K11.LGroundOperations {ℓ} ds Ω♯r using ( hasSeparation )
private module Bridge = K11.GenericBridge Ground.structure Ground.describesHost Ground.enumeration Ground.covers using ( module WithSeparation )
private module Separated = Bridge.WithSeparation Operations.hasSeparation using ( module AtOrder )
private module Theory = K11.LGroundTheory {ℓ} ds Ω♯r using ( ordinaryZFC; module WellOrders )
private module Embeddings = Forcing.GroundEmbedding.FromZFC Ground.structure Theory.ordinaryZFC Ground.describes using ( module AtGeneric )

module OnPositiveOrder (B R z : Ground.Carrier)
  (order : Forcing.ConditionOrder.ConditionOrder Ground.structure B R z)
  (base : Ground.Carrier) (base-positive : ⟨ Forcing.Generic.Positive Ground.structure B z base ⟩♯) where

  open Separated.AtOrder B R z order base base-positive public using ( filter; generic )

  private module Embedded = Embeddings.AtGeneric B R z order filter generic using ( module Extension )
  module Extension = Embedded.Extension using ( Carrier; structure; describesQ; module Theory; module WithChoice )
  private module Chosen = Extension.WithChoice Theory.WellOrders.hasWellOrder using ( ordinaryZFC )

  model : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
  model = Extension.structure

  model-ordinary-zfc : Extension.Theory.OrdinaryZFC
  model-ordinary-zfc = Chosen.ordinaryZFC

  module Naturals = Forcing.OrdinaryNaturals.FromZFC model model-ordinary-zfc Extension.describesQ using ( omega-natural; ω; natural-unique )
  module Hartogs = Forcing.OrdinaryHartogs.FromZFC model model-ordinary-zfc Extension.describesQ using ( hartogs; hartogs-law; hartogs-unique )

  model-hartogs : Extension.Carrier → Extension.Carrier
  model-hartogs = Hartogs.hartogs

  model-hartogs-law : (A : Extension.Carrier) → ⟨ Forcing.HartogsSyntax.Hartogs model (model-hartogs A) A ⟩♯
  model-hartogs-law = Hartogs.hartogs-law

  model-omega : Extension.Carrier
  model-omega = Naturals.ω

  model-omega-natural : ⟨ Forcing.OrdinaryNaturals.NaturalNumbers model model-omega ⟩♯
  model-omega-natural = Naturals.omega-natural

  model-first-hartogs : Extension.Carrier
  model-first-hartogs = model-hartogs model-omega

  model-second-hartogs : Extension.Carrier
  model-second-hartogs = model-hartogs model-first-hartogs
