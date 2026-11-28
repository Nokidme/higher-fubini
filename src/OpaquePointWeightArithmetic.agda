{-# OPTIONS --cubical --safe #-}
module OpaquePointWeightArithmetic where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Nat.Order using (_>_)
open import Cubical.Data.Rationals.Base using (ℚ)
import Cubical.Data.Rationals.Properties as Rat
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (point-weight2)
import RationalCounting as RC
import LocalWeightArithmetic as LA

abstract
  opaque-scalar : ℕ → ℚ
  opaque-scalar = LA.natural-rational

  opaque-scalar-β : (n : ℕ) → opaque-scalar n ≡ LA.natural-rational n
  opaque-scalar-β n = refl

  opaque-point-weight-from-loop-mass : {ℓ : Level} {E : Type ℓ}
    (tf : PiFinite2 E) (e : E) (S H Δ : ℕ)
    (Sp : S > 0) (Hp : H > 0) (Δp : Δ > 0)
    → hcard (PiFinite2.finite-loop-groupoids tf e) ≡ RC.r (S · H) Δ Δp
    → point-weight2 tf e ≡ Rat._·_ (opaque-scalar Δ)
        (Rat._·_ (RC.r 1 S Sp) (RC.r 1 H Hp))
  opaque-point-weight-from-loop-mass tf e S H Δ Sp Hp Δp p =
    LA.intrinsic-point-weight-from-loop-mass tf e S H Δ Sp Hp Δp p
