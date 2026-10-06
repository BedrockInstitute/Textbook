{-# OPTIONS --cubical --safe --guardedness #-}
module Origin where

open import Base.InternalClassical public
  using ( internal-excluded-middle; internal-double-negation )
open import V.Model public using ( V⊨ZF )
open import L.Model public using ( L⊨ZFC )
open import L.GCH.Theorem public using ( L⊨GCH )
