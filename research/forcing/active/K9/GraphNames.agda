{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Truth
open import FOL.ZFStructure using ( ZFStructure )
import NameKernel
import OrdinaryProfile

module K9.GraphNames
  {ℓ} (𝒮 : ZFStructure (hPropAlgebra ℓ))
  (families : NameKernel.Families 𝒮)
  (accessible : NameKernel.Accessibility 𝒮)
  (images : NameKernel.MemberImage 𝒮)
  (pow : OrdinaryProfile.PowerSet 𝒮)
  (κ w : ZFStructure.S 𝒮)
  where

import InternalCohenGraph
import InternalCohenValues

open InternalCohenGraph 𝒮 families accessible pow κ w public
  using ( checkNm; vertex; graph; graphCode; graph-spec; graph-entry; graphSupport; graph-support )
open InternalCohenValues 𝒮 families accessible pow κ w public using ( module AtGeneric )
