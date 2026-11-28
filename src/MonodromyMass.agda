{-# OPTIONS --cubical --safe #-}
module MonodromyMass where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Rationals.Base using (ℚ)
open import Cubical.Data.Rationals.Properties using (_·_)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid; component-weight)
open import TwoFinite using (PiFinite2)
open import GroupoidCardinality using (hcard)
open import OpaqueRationalSums using (qsum; qsum-β)
open import ActionWeights using (orbit-weight)
import OrbitWeightRatio as AM
import RationalCounting as RC
import FiniteOrbits as FO
import WeightedOrbitMass as WM
open import MonodromyAction

module _ {ℓ : Level} {B : Type ℓ} (base-finite : PiFinite2 B)
  (b₀ : B) (P : B → Type ℓ)
  (fiber-finite : (b : B) → PiFiniteGroupoid (P b)) where

  private
    α = component-action P fiber-finite b₀
    gf = fundamental-group-finite P fiber-finite b₀ base-finite
    sf = PiFiniteGroupoid.finite-components (fiber-finite b₀)
    w = component-weight (fiber-finite b₀)
    inv = component-action-preserves-weight P fiber-finite b₀

  MonodromyOrbit : Type ℓ
  MonodromyOrbit = FO.OrbitSet α gf sf

  fiber-weight-on-orbits : MonodromyOrbit → ℚ
  fiber-weight-on-orbits = WM.descended-weight α gf sf w inv

  monodromy-weighted-mass :
    qsum (MonodromyOrbit , FO.orbits-finite α gf sf)
      (λ o → orbit-weight α gf sf o · fiber-weight-on-orbits o)
    ≡ RC.r 1 (fst gf) (AM.group-positive α gf sf) · hcard (fiber-finite b₀)
  monodromy-weighted-mass = WM.invariant-weighted-orbit-mass α gf sf w inv
    ∙ cong (RC.r 1 (fst gf) (AM.group-positive α gf sf) ·_)
      (qsum-β (ST.∥ P b₀ ∥₂ , sf) w)

-- This is a theorem about actual monodromy orbit weights. Identifying the
-- intrinsic |π2 E|/|π1 E| weight with its appropriate higher-factor multiple
-- remains the separate, unproved fibration exact-sequence obligation.
