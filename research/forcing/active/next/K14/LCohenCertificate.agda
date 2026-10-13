{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K14.LCohenCertificate {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ )
open import K10.LDescribes {ℓ} Ω♯r using ( definableL )
open import K14.LCohenGround ds Ω♯r using ( ground; κ; B )
import Forcing.Cohen
import Forcing.OrdinaryOperations
import Forcing.CompletionCertificate
open import Forcing.Stable using ( ∣_∣¬¬ )

private module Cohen = Forcing.Cohen.FromZFC.OnCardinal 𝒮̄ʟ ground (definableL ds) κ using ( base; base-positive; carrier; order; relation )
private module Supplied = Forcing.CompletionCertificate.FromZFC.AtOrder 𝒮̄ʟ ground (definableL ds) Cohen.carrier Cohen.relation Cohen.carrier Cohen.order ∣ Cohen.base , Cohen.base-positive ∣¬¬ using ( certificate; presentation; module Source )

module Certificates = Forcing.CompletionCertificate.FromZFC.Certificates 𝒮̄ʟ ground (definableL ds) using ( Pt; module Nonzero )
module Source = Supplied.Source using ( CertifiedCompletion; compare; compare-id; module CertifiedCompletion )

abstract
  certificate : Source.CertifiedCompletion
  certificate = Supplied.certificate

  carrier-reading : Source.CertifiedCompletion.B certificate ≡ B
  carrier-reading = refl

identity : (b : Certificates.Pt (Source.CertifiedCompletion.B certificate))
  → Source.compare certificate certificate b ≡ b
identity = Source.compare-id certificate

module Nonzero = Certificates.Nonzero Supplied.presentation certificate
  (Forcing.OrdinaryOperations.FromZFC.hasSeparation 𝒮̄ʟ ground (definableL ds))
