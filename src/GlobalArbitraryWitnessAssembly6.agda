{-# OPTIONS --cubical --safe #-}
module GlobalArbitraryWitnessAssembly6 where

-- Every public and intermediate endpoint is written literally.  This avoids
-- forcing Agda to unfold private aliases for action, orbit, descended-weight,
-- or scalar data while composing the actual mass bridge with generator descent.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
import Cubical.Data.Nat as Nat
open import Cubical.Data.Rationals.Properties using (_·_; ·Assoc; ·Comm)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import FiniteGroupoid using (PiFiniteGroupoid; component-weight; point-weight; loop-size)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using
  (hcard2; component-weight2; point-weight2; identity-2-loop-count; identity-2-loop-count-positive)
import TotalPiFinite2 as TF
open import OpaqueRationalSums using (qsum; qsum-β)
open import MonodromyAction
import FiniteTransporters as FT
import FiniteOrbits as FO
import ComponentOrbits as CO
import FiniteTotalComponents as FC
import ActionWeights as AW
import WeightedOrbitMass as WM
import OrbitWeightRatio as OR
import RationalCounting as RC
open import GenericWeightAssembly using (generic-weight-assembly)
open import OpaquePointWeightArithmetic using (opaque-scalar)
open import SplitWeightComposeOnly using (local-point-weight-from-explicit-mass)
open import SplitBaseScalar using (actual-connected-base-scalar)
open import GlobalOrbitComparison using (compare-total-components-from-point-generators)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (b : B) (connected : isContr ST.∥ B ∥₂)
  (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c))
  (tf : PiFinite2 (Σ B P)) where

  abstract
    forward-base-literal : (x : P b)
      → equivFun (FC.total-components-equiv-monodromy-orbits
          base-fin b connected P fiber-fin) ST.∣ b , x ∣₂
        ≡ SQ.[ ST.∣ x ∣₂ ]
    forward-base-literal x = cong
      (equivFun (FC.raw-equiv-finite-orbits base-fin b connected P fiber-fin))
      (CO.base-orbit-path b connected P x)

    formula-from-supplied-loop-mass :
      ((x : P b) → hcard (PiFinite2.finite-loop-groupoids tf (b , x))
        ≡ RC.r (Nat._·_ (FT.stabilizer-count
            (component-action P fiber-fin b)
            (fundamental-group-finite P fiber-fin b base-fin)
            (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂)
            (loop-size (fiber-fin b) x))
            (identity-2-loop-count base-fin b)
            (identity-2-loop-count-positive base-fin b))
      → hcard2 tf ≡ hcard (fiber-fin b) · hcard2 base-fin
    formula-from-supplied-loop-mass mass =
      sym (qsum-β (ST.∥ Σ B P ∥₂ , PiFinite2.finite-components tf) (component-weight2 tf))
      ∙ generic-weight-assembly
          (component-action P fiber-fin b)
          (fundamental-group-finite P fiber-fin b base-fin)
          (PiFiniteGroupoid.finite-components (fiber-fin b))
          (PiFinite2.finite-components tf)
          (FC.total-components-equiv-monodromy-orbits base-fin b connected P fiber-fin)
          (component-weight (fiber-fin b))
          (component-action-preserves-weight P fiber-fin b)
          (component-weight2 tf)
          (opaque-scalar (identity-2-loop-count base-fin b))
          (compare-total-components-from-point-generators
            (component-action P fiber-fin b)
            (fundamental-group-finite P fiber-fin b base-fin)
            (fiber-fin b)
            (component-action-preserves-weight P fiber-fin b)
            (FC.total-components-equiv-monodromy-orbits base-fin b connected P fiber-fin)
            (λ x → b , x) forward-base-literal tf
            (opaque-scalar (identity-2-loop-count base-fin b))
            (AW.orbit-weight (component-action P fiber-fin b)
              (fundamental-group-finite P fiber-fin b base-fin)
              (PiFiniteGroupoid.finite-components (fiber-fin b)))
            (λ x → local-point-weight-from-explicit-mass
              base-fin P fiber-fin b tf x (mass x)))
      ∙ ·Assoc
          (opaque-scalar (identity-2-loop-count base-fin b))
          (RC.r 1 (fst (fundamental-group-finite P fiber-fin b base-fin))
            (OR.group-positive (component-action P fiber-fin b)
              (fundamental-group-finite P fiber-fin b base-fin)
              (PiFiniteGroupoid.finite-components (fiber-fin b))))
          (qsum (_ , PiFiniteGroupoid.finite-components (fiber-fin b))
            (component-weight (fiber-fin b)))
      ∙ cong₂ _·_ (actual-connected-base-scalar base-fin b connected P fiber-fin)
          (qsum-β (_ , PiFiniteGroupoid.finite-components (fiber-fin b))
            (component-weight (fiber-fin b)))
      ∙ ·Comm (hcard2 base-fin) (hcard (fiber-fin b))
