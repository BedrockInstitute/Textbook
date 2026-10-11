{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )

module K14.LCohenCompatibility {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import K14.LCohenModel nr Ω♯r public
  using ( structure; Carrier; inhabitant; equality-reflects; equality-realizes
        ; modelsZFC; ordinaryZFC; models-not-continuum; not-continuum )
open import K14.LCohenModel nr Ω♯r using ( sheafQ )
open import FOL.Syntax using ( ¬̇_ )
import FOL.Semantics
import Compatibility.OrdinaryTheory
import Compatibility.ContinuumSyntax
import Forcing.OrdinaryProfileAlignment
import Forcing.ContinuumPredicateAlignment
import K14.LCohenContinuum

private module Theory = Compatibility.OrdinaryTheory structure using ( OrdinaryZFC )
private module Sentences = Compatibility.ContinuumSyntax structure using ( GCHωsent; ¬CHsent )
private module Literal = FOL.Semantics.At structure (sheafTruth (ZFStructure.S structure)) (ZFStructure.S structure) id using ( _⊨_ )

abstract
  historical-ordinary-zfc : Theory.OrdinaryZFC
  historical-ordinary-zfc = Forcing.OrdinaryProfileAlignment.FromZFC.ordinaryZFC structure ordinaryZFC sheafQ nr

  models-historical-not-ch : ⟨ Literal._⊨_ [] Sentences.¬CHsent ⟩♯
  models-historical-not-ch = subst ⟨_⟩♯
    (sym (Forcing.ContinuumPredicateAlignment.FromZFC.not-ch-sentence-reading structure ordinaryZFC sheafQ nr))
    not-continuum

  models-historical-not-gch-omega : ⟨ Literal._⊨_ [] (¬̇ Sentences.GCHωsent) ⟩♯
  models-historical-not-gch-omega = subst ⟨_⟩♯
    (sym (Forcing.ContinuumPredicateAlignment.FromZFC.not-omega-sentence-reading structure ordinaryZFC sheafQ nr))
    (K14.LCohenContinuum.not-omega-continuum nr Ω♯r)
