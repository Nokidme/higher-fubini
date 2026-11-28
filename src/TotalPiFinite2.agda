{-# OPTIONS --cubical --safe #-}
module TotalPiFinite2 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
open import LoopCardinality using (double-loop-translation)
import FiniteTotalComponents as FC
import FiniteHomSpaces as FH
import FiniteTruncatedFibers as TF

private
  truncate-finite-set : {ℓ : Level} {X : Type ℓ} → isFinSet X → isFinSet ST.∥ X ∥₂
  truncate-finite-set fin = EquivPresIsFinSet
    (invEquiv (ST.setTruncIdempotent≃ (isFinSet→isSet fin))) fin

module _ {ℓ : Level} {B : Type ℓ} (base-finite : PiFinite2 B)
  (P : B → Type ℓ) (fiber-finite : (b : B) → PiFiniteGroupoid (P b)) where

  total-space-is2Groupoid : is2Groupoid (Σ B P)
  total-space-is2Groupoid = isOfHLevelΣ 4 (PiFinite2.two-type base-finite)
    (λ b → isGroupoid→is2Groupoid (PiFiniteGroupoid.groupoid (fiber-finite b)))

  total-loop-components-finite : (b : B) (x : P b)
    → isFinSet ST.∥ (b , x) ≡ (b , x) ∥₂
  total-loop-components-finite b x = TF.FiniteTruncatedTotalComponents
    (FH.total-loop-projection base-finite P fiber-finite b x)
    (PiFiniteGroupoid.finite-components (PiFinite2.finite-loop-groupoids base-finite b))
    (λ p → truncate-finite-set (FH.finite-total-loop-fiber base-finite P fiber-finite b x p))
    (λ p → truncate-finite-set
      (PiFiniteGroupoid.finite-loops (PiFinite2.finite-loop-groupoids base-finite b) p))

  total-loop-groupoid-finite : (e : Σ B P) → PiFiniteGroupoid (e ≡ e)
  PiFiniteGroupoid.groupoid (total-loop-groupoid-finite e) =
    total-space-is2Groupoid e e
  PiFiniteGroupoid.finite-components (total-loop-groupoid-finite (b , x)) =
    total-loop-components-finite b x
  PiFiniteGroupoid.finite-loops (total-loop-groupoid-finite (b , x)) q =
    EquivPresIsFinSet (double-loop-translation q)
      (FH.finite-total-double-loops base-finite P fiber-finite b x)

  -- Unlike the earlier component-only result, this supplies ALL intrinsic
  -- finiteness fields of the actual total space. No cardinality equation is
  -- a field, hypothesis, or hidden definition.
  total-pi-finite2 : (b₀ : B) → isContr ST.∥ B ∥₂ → PiFinite2 (Σ B P)
  PiFinite2.two-type (total-pi-finite2 b₀ connected) = total-space-is2Groupoid
  PiFinite2.finite-components (total-pi-finite2 b₀ connected) =
    FC.total-components-finite base-finite b₀ connected P fiber-finite
  PiFinite2.finite-loop-groupoids (total-pi-finite2 b₀ connected) =
    total-loop-groupoid-finite
