{-# OPTIONS --cubical --safe #-}
module SplitLoopEndpointConversion where

-- This isolates the potentially hidden elaboration step in the original
-- direct candidate: LoopMassReduction spells the denominator with
-- LoopCardinality, while the candidate spells it with TwoCardinality.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Nat.Order using (_>_)
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
import TwoCardinality as TC
import LoopCardinality as LC
import RationalCounting as RC

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B) (b : B) where

  private
    lf = PiFinite2.finite-loop-groupoids base-fin b

  -- If this checks by refl, the numerical denominator and its positive-witness
  -- spelling are definitionally identical, rather than merely propositionally
  -- equal.  This excludes that conversion as the source of stalled inference.
  loop-denominator-defeq : LC.pi2-size b lf ≡ TC.identity-2-loop-count base-fin b
  loop-denominator-defeq = refl

  loop-denominator-positive-defeq : LC.pi2-positive b lf
    ≡ TC.identity-2-loop-count-positive base-fin b
  loop-denominator-positive-defeq = refl

  ratio-endpoint-defeq : (n : ℕ)
    → RC.r n (LC.pi2-size b lf) (LC.pi2-positive b lf)
      ≡ RC.r n (TC.identity-2-loop-count base-fin b)
          (TC.identity-2-loop-count-positive base-fin b)
  ratio-endpoint-defeq n = refl
