{-# OPTIONS --cubical --safe #-}
module HCardOpaqueEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard; hcard-equivalence-invariant)

-- A separate opaque interface for equivalence invariance.  Its callers state
-- the source and target types explicitly, avoiding elaboration of record
-- witnesses while inferring the equivalence endpoints.
abstract
  hcard-equivalence-opaque : {ℓ : Level} {X Y : Type ℓ}
    (e : X ≃ Y) (xf : PiFiniteGroupoid X) (yf : PiFiniteGroupoid Y)
    → hcard xf ≡ hcard yf
  hcard-equivalence-opaque e xf yf = hcard-equivalence-invariant e xf yf
