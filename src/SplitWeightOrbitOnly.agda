{-# OPTIONS --cubical --safe #-}
module SplitWeightOrbitOnly where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Rationals.Base using (ℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import FiniteGroupoid using (PiFiniteGroupoid; point-weight)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (identity-2-loop-count)
import MonodromyAction as MA
import FiniteTransporters as FT
import ActionWeights as AW
import RationalCounting as RC
open import OpaquePointWeightArithmetic using (opaque-scalar)
open import GenericWeightAssembly using (replace-stabilizer-weight)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c))
  (b : B) where

  -- This declaration exposes the constructor comparison independently of all
  -- loop-mass arithmetic. Its stabilizer/action data are fully explicit.
  abstract
    local-orbit-constructor-comparison : (x : P b)
      → Rat._·_ (opaque-scalar (identity-2-loop-count base-fin b))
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
            (point-weight (fiber-fin b) x))
        ≡ Rat._·_ (opaque-scalar (identity-2-loop-count base-fin b))
            (Rat._·_
              (AW.orbit-weight
                (MA.component-action P fiber-fin b)
                (MA.fundamental-group-finite P fiber-fin b base-fin)
                (PiFiniteGroupoid.finite-components (fiber-fin b)) SQ.[ ST.∣ x ∣₂ ])
              (point-weight (fiber-fin b) x))
    local-orbit-constructor-comparison x =
      replace-stabilizer-weight
        (MA.component-action P fiber-fin b)
        (MA.fundamental-group-finite P fiber-fin b base-fin)
        (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂
        (opaque-scalar (identity-2-loop-count base-fin b))
        (point-weight (fiber-fin b) x)
