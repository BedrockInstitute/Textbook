{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )

module K14.LCohenCertificate {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isSheafL )
open import Base.DoubleNegationSheaf using ( ∣_∣♯ )
open import K14.LCohenGround nr Ω♯r using ( ground; κ; B )
import Forcing.Cohen
import Forcing.OrdinaryOperations
import Forcing.CompletionCertificate

private module Cohen = Forcing.Cohen.FromZFC.OnCardinal 𝒮ʟ ground isSheafL nr κ using ( base; base-positive; carrier; order; relation )
private module Supplied = Forcing.CompletionCertificate.FromZFC.AtOrder 𝒮ʟ ground isSheafL nr Cohen.carrier Cohen.relation Cohen.carrier Cohen.order ∣ Cohen.base , Cohen.base-positive ∣♯ using ( certificate; presentation; module Source )

module Certificates = Forcing.CompletionCertificate.FromZFC.Certificates 𝒮ʟ ground isSheafL using ( Pt; module Nonzero )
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
  (Forcing.OrdinaryOperations.FromZFC.hasSeparation 𝒮ʟ ground isSheafL)
