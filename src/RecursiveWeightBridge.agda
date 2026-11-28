{-# OPTIONS --cubical --safe #-}
module RecursiveWeightBridge where

-- A standalone bridge to the existing intrinsic definitions.
-- Verification status is recorded separately from this source.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp→isSet)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
open import GroupoidCardinality using (hcard; sumFinite; ℚAdd)
open import FiniteEvaluation using (finiteSum-ext)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using
  (point-weight2; component-weight2; hcard2;
   loop-component-count; loop-component-count-positive;
   identity-2-loop-count; identity-2-loop-count-positive)
open import LoopCardinality using (loop-hcard-ratio)
open import RationalReciprocal using (one; reciprocal-ratios)
import RationalCounting as RC

-- The direct standalone bridge: no connectedness or chosen representative.
-- Its proof is the pointwise algebra already used in PathFibration,
-- with no hcard2-connected conversion needed.
loop-point-product : {ℓ : Level} {Y : Type ℓ}
  → (fin : PiFinite2 Y) → (y : Y)
  → Rat._·_ (hcard (PiFinite2.finite-loop-groupoids fin y))
      (point-weight2 fin y) ≡ one
loop-point-product fin y =
  cong (λ q → Rat._·_ q (point-weight2 fin y))
    (loop-hcard-ratio y (PiFinite2.finite-loop-groupoids fin y))
  ∙ reciprocal-ratios (loop-component-count fin y)
      (identity-2-loop-count fin y)
      (loop-component-count-positive fin y)
      (identity-2-loop-count-positive fin y)

module _ {ℓ : Level} {Y : Type ℓ} (fin : PiFinite2 Y) where

  -- Explicit positive-ratio reciprocal of the loop cardinality.
  -- Both its numerator and denominator are positive by existing lemmas.
  reciprocal-loop-weight : Y → ℚ
  reciprocal-loop-weight y = RC.r (identity-2-loop-count fin y)
    (loop-component-count fin y) (loop-component-count-positive fin y)

  point-weight-is-recursive-inverse : (y : Y)
    → point-weight2 fin y ≡ reciprocal-loop-weight y
  point-weight-is-recursive-inverse y = refl

  -- The proof field connects the explicit ratio with the actual loop hcard;
  -- no inverse of an empty type or zero rational is being formed.
  certified-loop-reciprocal : (y : Y)
    → Σ[ q ∈ ℚ ]
        (Rat._·_ (hcard (PiFinite2.finite-loop-groupoids fin y)) q ≡ one)
  certified-loop-reciprocal y = reciprocal-loop-weight y , loop-point-product fin y

  -- Set-truncation descent, not choice of one point per component.
  recursive-component-weight : ST.∥ Y ∥₂ → ℚ
  recursive-component-weight = ST.rec isSetℚ
    (λ y → fst (certified-loop-reciprocal y))

  component-weight-is-recursive : (c : ST.∥ Y ∥₂)
    → component-weight2 fin c ≡ recursive-component-weight c
  component-weight-is-recursive =
    ST.elim (λ c → isProp→isSet (isSetℚ _ _))
      point-weight-is-recursive-inverse

  -- Source-facing version of hcard2(Y) = Σ_[y] 1/hcard(Ω_y Y).
  -- The summand is the certified reciprocal above, descended to π0 Y.
  hcard2-recursive-weight : hcard2 fin
    ≡ sumFinite (PiFinite2.finite-components fin) recursive-component-weight
  hcard2-recursive-weight =
    finiteSum-ext ℚAdd (PiFinite2.finite-components fin)
      (component-weight2 fin) recursive-component-weight
      component-weight-is-recursive

-- Further claims intentionally absent:
-- * a total reciprocal function ℚ → ℚ or uniqueness/field abstraction;
-- * an arbitrary-level recursive hcard implementation;
-- * agreement with infinite/nonstandard cardinality extensions;
-- * definitional normalization of any K₂ cardinality calculation.
