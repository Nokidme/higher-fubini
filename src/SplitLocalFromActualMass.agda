{-# OPTIONS --cubical --safe #-}
module SplitLocalFromActualMass where

open import Cubical.Foundations.Prelude
import Cubical.Data.Nat as Nat
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import FiniteGroupoid using (PiFiniteGroupoid; point-weight; loop-size)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (point-weight2; identity-2-loop-count; identity-2-loop-count-positive)
import MonodromyAction as MA
import FiniteTransporters as FT
import ActionWeights as AW
import TotalPiFinite2 as TF
import RationalCounting as RC
open import OpaquePointWeightArithmetic using (opaque-scalar)
open import SplitStructureComparison using (actual-total-loop-witness-comparison)
import SplitWeightComposeOnly as SW

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c))
  (b : B) (tf : PiFinite2 (Σ B P)) where

  abstract
    local-weight-from-constructed-loop-mass : (x : P b)
      → hcard (TF.total-loop-groupoid-finite base-fin P fiber-fin (b , x))
        ≡ RC.r
            (Nat._·_ (FT.stabilizer-count
              (MA.component-action P fiber-fin b)
              (MA.fundamental-group-finite P fiber-fin b base-fin)
              (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂)
              (loop-size (fiber-fin b) x))
            (identity-2-loop-count base-fin b)
            (identity-2-loop-count-positive base-fin b)
      → point-weight2 tf (b , x)
        ≡ Rat._·_ (opaque-scalar (identity-2-loop-count base-fin b))
          (Rat._·_ (AW.orbit-weight
            (MA.component-action P fiber-fin b)
            (MA.fundamental-group-finite P fiber-fin b base-fin)
            (PiFiniteGroupoid.finite-components (fiber-fin b)) SQ.[ ST.∣ x ∣₂ ])
            (point-weight (fiber-fin b) x))
    local-weight-from-constructed-loop-mass x mass =
      SW.local-point-weight-from-explicit-mass base-fin P fiber-fin b tf x
        (actual-total-loop-witness-comparison base-fin P fiber-fin tf b x ∙ mass)
