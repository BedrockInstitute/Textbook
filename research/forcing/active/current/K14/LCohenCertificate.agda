{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K14.LCohenCertificate {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import K14.LCohenGround lem using ( ground; κ; B )
import Forcing.Cohen
import Forcing.OrdinaryOperations
import Forcing.CompletionCertificate

private module Cohen = Forcing.Cohen.FromZFC.OnCardinal 𝒮ʟ ground lem κ
private module Supplied = Forcing.CompletionCertificate.FromZFC.AtOrder 𝒮ʟ ground lem Cohen.carrier Cohen.relation Cohen.carrier Cohen.order ∣ Cohen.base , Cohen.base-positive ∣₁

module Certificates = Forcing.CompletionCertificate.FromZFC.Certificates 𝒮ʟ ground
module Source = Supplied.Source

abstract
  certificate : Source.CertifiedCompletion
  certificate = Supplied.certificate

  carrier-reading : Source.CertifiedCompletion.B certificate ≡ B
  carrier-reading = refl

identity : (b : Certificates.Pt (Source.CertifiedCompletion.B certificate))
  → Source.compare certificate certificate b ≡ b
identity = Source.compare-id certificate

module Nonzero = Certificates.Nonzero Supplied.presentation certificate
  (Forcing.OrdinaryOperations.FromZFC.hasSeparation 𝒮ʟ ground)
