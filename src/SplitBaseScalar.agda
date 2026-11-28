{-# OPTIONS --cubical --safe #-}
module SplitBaseScalar where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Order using (isProp≤)
open import Cubical.Data.Rationals.Properties using (_·_)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
import TwoCardinality as TC
import MonodromyAction as MA
import OrbitWeightRatio as OR
import RationalCounting as RC
import LocalWeightArithmetic as LA
open import OpaquePointWeightArithmetic using (opaque-scalar; opaque-scalar-β)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (b : B) (connected : isContr ST.∥ B ∥₂)
  (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c)) where
  private
    α = MA.component-action P fiber-fin b
    gf = MA.fundamental-group-finite P fiber-fin b base-fin
    sf = PiFiniteGroupoid.finite-components (fiber-fin b)
    Δ = TC.identity-2-loop-count base-fin b
    gp = OR.group-positive α gf sf

  abstract
    actual-connected-base-scalar : opaque-scalar Δ · RC.r 1 (fst gf) gp ≡ TC.hcard2 base-fin
    actual-connected-base-scalar =
      cong (_· RC.r 1 (fst gf) gp) (opaque-scalar-β Δ)
      ∙ LA.natural-times-reciprocal Δ (fst gf) LA.one-positive gp
      ∙ cong (RC.r Δ (fst gf))
          (isProp≤ gp (TC.loop-component-count-positive base-fin b))
      ∙ sym (TC.hcard2-connected base-fin b connected)
