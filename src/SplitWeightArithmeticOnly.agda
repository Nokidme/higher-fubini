{-# OPTIONS --cubical --safe #-}
module SplitWeightArithmeticOnly where

-- This module deliberately has no Fubini or LoopMassReduction import.
-- Its only mass input is supplied explicitly by the caller.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Nat as Nat
open import Cubical.Data.Nat.Order using (_>_)
open import Cubical.Data.Rationals.Base using (ℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import FiniteGroupoid using (PiFiniteGroupoid; loop-size; loop-size-positive)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (point-weight2; identity-2-loop-count; identity-2-loop-count-positive)
import MonodromyAction as MA
import FiniteTransporters as FT
import RationalCounting as RC
open import OpaquePointWeightArithmetic using
  (opaque-scalar; opaque-point-weight-from-loop-mass)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c))
  (b : B) where

  -- The full stabilizer, fundamental-group, component, and loop-count
  -- expressions are intentionally public here so this declaration can be
  -- target-probed without relying on private abbreviations.
  abstract
    local-point-weight-arithmetic : (tf : PiFinite2 (Σ B P)) (x : P b)
      → hcard (PiFinite2.finite-loop-groupoids tf (b , x))
          ≡ RC.r
              (Nat._·_
                (FT.stabilizer-count
                  (MA.component-action P fiber-fin b)
                  (MA.fundamental-group-finite P fiber-fin b base-fin)
                  (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂)
                (loop-size (fiber-fin b) x))
              (identity-2-loop-count base-fin b)
              (identity-2-loop-count-positive base-fin b)
      → point-weight2 tf (b , x)
        ≡ Rat._·_ (opaque-scalar (identity-2-loop-count base-fin b))
            (Rat._·_
              (RC.r 1
                (FT.stabilizer-count
                  (MA.component-action P fiber-fin b)
                  (MA.fundamental-group-finite P fiber-fin b base-fin)
                  (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂)
                (FT.stabilizer-positive
                  (MA.component-action P fiber-fin b)
                  (MA.fundamental-group-finite P fiber-fin b base-fin)
                  (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂))
              (RC.r 1 (loop-size (fiber-fin b) x)
                (loop-size-positive (fiber-fin b) x)))
    local-point-weight-arithmetic tf x actual-loop-mass =
      opaque-point-weight-from-loop-mass tf (b , x)
        (FT.stabilizer-count
          (MA.component-action P fiber-fin b)
          (MA.fundamental-group-finite P fiber-fin b base-fin)
          (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂)
        (loop-size (fiber-fin b) x)
        (identity-2-loop-count base-fin b)
        (FT.stabilizer-positive
          (MA.component-action P fiber-fin b)
          (MA.fundamental-group-finite P fiber-fin b base-fin)
          (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂)
        (loop-size-positive (fiber-fin b) x)
        (identity-2-loop-count-positive base-fin b)
        actual-loop-mass
