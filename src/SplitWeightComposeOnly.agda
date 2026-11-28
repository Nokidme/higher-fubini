{-# OPTIONS --cubical --safe #-}
module SplitWeightComposeOnly where

-- This module uses only the two isolated weight declarations. In particular,
-- the sole mass premise remains an explicit input to the public theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Nat as Nat
open import Cubical.Data.Nat.Order using (_>_)
open import Cubical.Data.Rationals.Base using (ℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import FiniteGroupoid using (PiFiniteGroupoid; point-weight; loop-size; loop-size-positive)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (point-weight2; identity-2-loop-count; identity-2-loop-count-positive)
import MonodromyAction as MA
import FiniteTransporters as FT
import ActionWeights as AW
import RationalCounting as RC
open import OpaquePointWeightArithmetic using (opaque-scalar)
open import SplitWeightArithmeticOnly
open import SplitWeightOrbitOnly

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c))
  (b : B) where

  -- The final concrete point-weight law has no hidden premise: the actual
  -- loop mass appears explicitly at its public boundary.
  abstract
    local-point-weight-from-explicit-mass : (tf : PiFinite2 (Σ B P)) (x : P b)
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
              (AW.orbit-weight
                (MA.component-action P fiber-fin b)
                (MA.fundamental-group-finite P fiber-fin b base-fin)
                (PiFiniteGroupoid.finite-components (fiber-fin b)) SQ.[ ST.∣ x ∣₂ ])
              (point-weight (fiber-fin b) x))
    local-point-weight-from-explicit-mass tf x actual-loop-mass =
      SplitWeightArithmeticOnly.local-point-weight-arithmetic
        base-fin P fiber-fin b tf x actual-loop-mass
      ∙ SplitWeightOrbitOnly.local-orbit-constructor-comparison
        base-fin P fiber-fin b x
