{-# OPTIONS --cubical --safe #-}
module LocalWeightArithmetic where

-- Arithmetic bridge for the existing intrinsic point weight of an actual
-- Pi-finite 2-type.  The displayed loop-mass equality below is an explicit
-- premise: this module neither proves nor assumes it globally.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Nat.Order using
  (_>_; _≤_; suc-≤-suc; zero-≤; ≤-trans; ≤-·k; <→≢)
open import Cubical.Data.Nat.Properties using (·-identityˡ; ·-comm)
open import Cubical.Data.Empty as Empty using ()
import Cubical.Data.Int as Int
open import Cubical.Data.NatPlusOne.Base using (ℕ₊₁; 1+_)
import Cubical.Data.NatPlusOne.Properties as NPO
open import Cubical.Data.Rationals.Base using
  (ℚ; [_/_]; eq/; eq/⁻¹; ℕ₊₁→ℤ)
import Cubical.Data.Rationals.Properties as Rat

open import FiniteGroupoid using (PiFiniteGroupoid; positive-denominator)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using
  (point-weight2; loop-component-count; loop-component-count-positive;
   identity-2-loop-count; identity-2-loop-count-positive)
open import LoopCardinality using (loop-hcard-ratio)
import RationalCounting as RC

-- The canonical positive witness used to view a natural as a rational with
-- denominator one.  It is definitionally the witness used by the parent
-- assembly's Δℚ.
one-positive : 1 > 0
one-positive = suc-≤-suc zero-≤

-- Natural numbers as rationals, with denominator one.
natural-rational : ℕ → ℚ
natural-rational Δ = RC.r Δ 1 one-positive

-- Positive factors have a positive product.  The proof uses only the
-- constructive order on naturals.
abstract
  positive-product : (a b : ℕ) → a > 0 → b > 0 → a · b > 0
  positive-product a b ap bp = ≤-trans
    (subst (λ z → 1 ≤ z) (sym (·-identityˡ b)) bp) (≤-·k ap)

-- The positive denominator of a product is the product of the positive
-- denominators.  Keeping this abstract prevents downstream fraction
-- normalization from expanding this representation detail.
abstract
  positive-denominator-product : (a b : ℕ) (ap : a > 0) (bp : b > 0)
    → positive-denominator (a · b) (positive-product a b ap bp)
      ≡ positive-denominator a ap NPO.·₊₁ positive-denominator b bp
  positive-denominator-product zero b ap bp = Empty.rec (<→≢ ap refl)
  positive-denominator-product (suc a) zero ap bp = Empty.rec (<→≢ bp refl)
  positive-denominator-product (suc a) (suc b) ap bp = refl

-- Parent-facing rational representation bridge:
--   (Δ / 1) · (1 / a) = Δ / a.
-- `onepos` is explicit so callers may use precisely their chosen proof of
-- positivity; no proof-irrelevance conversion is required at call sites.
abstract
  natural-times-reciprocal : (Δ a : ℕ) (onepos : 1 > 0) (ap : a > 0)
    → Rat._·_ (RC.r Δ 1 onepos) (RC.r 1 a ap) ≡ RC.r Δ a ap
  natural-times-reciprocal Δ a onepos ap = eq/ _ _
    (sym (Int.·Assoc (Int.pos Δ) (Int.pos 1)
      (ℕ₊₁→ℤ (positive-denominator a ap)))
     ∙ cong (Int.pos Δ Int.·_)
         (sym (RC.positive-denominator-product
           (positive-denominator 1 onepos)
           (positive-denominator a ap))))

-- The product of two reciprocal positive cardinalities is the reciprocal
-- of their product.  It is a direct quotient-representation calculation.
abstract
  reciprocal-product : (a b : ℕ) (ap : a > 0) (bp : b > 0)
    → Rat._·_ (RC.r 1 a ap) (RC.r 1 b bp)
      ≡ RC.r 1 (a · b) (positive-product a b ap bp)
  reciprocal-product a b ap bp = eq/ _ _
    (cong (λ z → (Int.pos 1 Int.· Int.pos 1) Int.· ℕ₊₁→ℤ z)
        (positive-denominator-product a b ap bp)
     ∙ sym (Int.·Assoc (Int.pos 1) (Int.pos 1)
         (ℕ₊₁→ℤ
           (positive-denominator a ap NPO.·₊₁ positive-denominator b bp)))
     ∙ cong (Int.pos 1 Int.·_) (Int.·IdL
         (ℕ₊₁→ℤ
           (positive-denominator a ap NPO.·₊₁ positive-denominator b bp))))

-- Equality of positive fractions can be inverted constructively.  This
-- extracts the cross-product equality with `eq/⁻¹` from the exact Cubical
-- rational quotient representation, then applies RC.r-cross-multiply.
-- No field structure or nonconstructive cancellation is used.
abstract
  invert-positive-ratio : (m n a b : ℕ)
    (mp : m > 0) (np : n > 0) (ap : a > 0) (bp : b > 0)
    → RC.r m n np ≡ RC.r a b bp
    → RC.r n m mp ≡ RC.r b a ap
  invert-positive-ratio m n a b mp np ap bp p =
    RC.r-cross-multiply n b m a mp ap cross
    where
    raw-cross : Int.pos m Int.· ℕ₊₁→ℤ (positive-denominator b bp)
      ≡ Int.pos a Int.· ℕ₊₁→ℤ (positive-denominator n np)
    raw-cross = eq/⁻¹
      (Int.pos m , positive-denominator n np)
      (Int.pos a , positive-denominator b bp) p

    cross : n · a ≡ b · m
    cross = Int.injPos
      (Int.pos·pos n a
       ∙ Int.·Comm (Int.pos n) (Int.pos a)
       ∙ cong (Int.pos a Int.·_)
           (sym (cong Int.pos (RC.positive-denominator-value n np)))
       ∙ sym raw-cross
       ∙ cong (Int.pos m Int.·_)
           (cong Int.pos (RC.positive-denominator-value b bp))
       ∙ sym (Int.pos·pos m b)
       ∙ cong Int.pos (·-comm m b))

-- The loop-mass premise is the only intentionally open mathematical input.
-- Its left hand side is hcard of the actual loop groupoid selected by the
-- actual `PiFinite2` structure, and the conclusion is the existing intrinsic
-- `point-weight2 totalfin e`, not a surrogate definition.
intrinsic-point-weight-from-loop-mass
  : {ℓ : Level} {E : Type ℓ}
  → (totalfin : PiFinite2 E) (e : E)
  → (stabilizerOrder fiberLoopOrder baseDoubleLoopOrder : ℕ)
  → (stabilizerPositive : stabilizerOrder > 0)
  → (fiberLoopPositive : fiberLoopOrder > 0)
  → (baseDoubleLoopPositive : baseDoubleLoopOrder > 0)
  → hcard (PiFinite2.finite-loop-groupoids totalfin e)
      ≡ RC.r (stabilizerOrder · fiberLoopOrder)
          baseDoubleLoopOrder baseDoubleLoopPositive
  → point-weight2 totalfin e
      ≡ Rat._·_ (natural-rational baseDoubleLoopOrder)
        (Rat._·_ (RC.r 1 stabilizerOrder stabilizerPositive)
          (RC.r 1 fiberLoopOrder fiberLoopPositive))
intrinsic-point-weight-from-loop-mass totalfin e S H Δ Sp Hp Δp loop-mass =
  invert-positive-ratio
    (loop-component-count totalfin e) (identity-2-loop-count totalfin e)
    (S · H) Δ
    (loop-component-count-positive totalfin e)
    (identity-2-loop-count-positive totalfin e)
    (positive-product S H Sp Hp) Δp
    (sym (loop-hcard-ratio e (PiFinite2.finite-loop-groupoids totalfin e))
     ∙ loop-mass)
  ∙ sym (natural-times-reciprocal Δ (S · H) one-positive
      (positive-product S H Sp Hp))
  ∙ cong (λ z → Rat._·_ (natural-rational Δ) z)
      (sym (reciprocal-product S H Sp Hp))

-- Short downstream name for the public actual-weight bridge.
point-weight2-from-loop-mass = intrinsic-point-weight-from-loop-mass
