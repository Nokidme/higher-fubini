{-# OPTIONS --cubical --safe #-}
module GenericLowDimensional where

-- Compatibility is proved from certified inverse uniqueness, not installed
-- in recursive finiteness or in the definition of generic cardinality.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
open import GenericFinite
open import GenericGeometryBridges
open import GenericRational using (natℚ; qone; inverse-unique)
open import GenericCardinality
open import FiniteGroupoid using
  (PiFiniteGroupoid; point-weight; component-weight; loop-size; loop-size-positive)
open import GroupoidCardinality using (hcard; hcard-structure-independent)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using
  (point-weight2; component-weight2; hcard2; hcard2-structure-independent)
open import OpaqueRationalSums using (qsum; qsum-β; qsum-ext)
open import LocalWeightArithmetic using (one-positive; natural-times-reciprocal)
open import RationalReciprocal using (reciprocal-ratios)
open import RecursiveWeightBridge using (loop-point-product)
import RationalCounting as RC

private
  variable
    ℓ : Level
    X : Type ℓ

old-point-weight-unit : (f : PF 1 X) (x : X)
  → Rat._·_ (hcardN 0 (PF-loop {n = 0} f x))
      (point-weight (PF1→PiFiniteGroupoid f) x) ≡ qone
old-point-weight-unit f x =
  Rat.·Comm (natℚ (loop-size (PF1→PiFiniteGroupoid f) x))
    (point-weight (PF1→PiFiniteGroupoid f) x)
  ∙ reciprocal-ratios 1 (loop-size (PF1→PiFiniteGroupoid f) x)
      one-positive (loop-size-positive (PF1→PiFiniteGroupoid f) x)

pointWeightN1-point-weight : (f : PF 1 X) (x : X)
  → pointWeightN {n = 0} f x ≡ point-weight (PF1→PiFiniteGroupoid f) x
pointWeightN1-point-weight f x = inverse-unique
  (hcardN 0 (PF-loop {n = 0} f x))
  (pointWeightN {n = 0} f x) (point-weight (PF1→PiFiniteGroupoid f) x)
  (pointWeightN-unit {n = 0} f x) (old-point-weight-unit f x)

componentWeightN1-component-weight : (f : PF 1 X) (c : ST.∥ X ∥₂)
  → componentWeightN {n = 0} f c ≡ component-weight (PF1→PiFiniteGroupoid f) c
componentWeightN1-component-weight f =
  ST.elim (λ _ → isProp→isSet (isSetℚ _ _)) (pointWeightN1-point-weight f)

hcardN1-hcard : (f : PF 1 X)
  → hcardN 1 f ≡ hcard (PF1→PiFiniteGroupoid f)
hcardN1-hcard f = qsum-ext (_ , PF-components {n = 1} f)
  (componentWeightN {n = 0} f) (component-weight (PF1→PiFiniteGroupoid f))
  (componentWeightN1-component-weight f)
  ∙ qsum-β (_ , PF-components {n = 1} f) (component-weight (PF1→PiFiniteGroupoid f))

-- The witness of the old notion need not be the canonical bridge image.
hcardN1-hcard-any : (f : PF 1 X) (g : PiFiniteGroupoid X)
  → hcardN 1 f ≡ hcard g
hcardN1-hcard-any f g = hcardN1-hcard f
  ∙ hcard-structure-independent (PF1→PiFiniteGroupoid f) g

natural-times-pointWeightN1 : (f : PF 1 X) (x : X) (k : ℕ)
  → Rat._·_ (natℚ k) (pointWeightN {n = 0} f x)
    ≡ RC.r k (loop-size (PF1→PiFiniteGroupoid f) x)
        (loop-size-positive (PF1→PiFiniteGroupoid f) x)
natural-times-pointWeightN1 f x k =
  cong (Rat._·_ (natℚ k)) (pointWeightN1-point-weight f x)
  ∙ natural-times-reciprocal k (loop-size (PF1→PiFiniteGroupoid f) x)
      one-positive (loop-size-positive (PF1→PiFiniteGroupoid f) x)

pointWeightN2-point-weight2 : (f : PF 2 X) (x : X)
  → pointWeightN {n = 1} f x ≡ point-weight2 (PF2→PiFinite2 f) x
pointWeightN2-point-weight2 f x = inverse-unique
  (hcardN 1 (PF-loop {n = 1} f x))
  (pointWeightN {n = 1} f x) (point-weight2 (PF2→PiFinite2 f) x)
  (pointWeightN-unit {n = 1} f x)
  (cong (λ q → Rat._·_ q (point-weight2 (PF2→PiFinite2 f) x))
      (hcardN1-hcard (PF-loop {n = 1} f x))
    ∙ loop-point-product (PF2→PiFinite2 f) x)

componentWeightN2-component-weight2 : (f : PF 2 X) (c : ST.∥ X ∥₂)
  → componentWeightN {n = 1} f c ≡ component-weight2 (PF2→PiFinite2 f) c
componentWeightN2-component-weight2 f =
  ST.elim (λ _ → isProp→isSet (isSetℚ _ _)) (pointWeightN2-point-weight2 f)

hcardN2-hcard2 : (f : PF 2 X)
  → hcardN 2 f ≡ hcard2 (PF2→PiFinite2 f)
hcardN2-hcard2 f = qsum-ext (_ , PF-components {n = 2} f)
  (componentWeightN {n = 1} f) (component-weight2 (PF2→PiFinite2 f))
  (componentWeightN2-component-weight2 f)
  ∙ qsum-β (_ , PF-components {n = 2} f) (component-weight2 (PF2→PiFinite2 f))

hcardN2-hcard2-any : (f : PF 2 X) (g : PiFinite2 X)
  → hcardN 2 f ≡ hcard2 g
hcardN2-hcard2-any f g = hcardN2-hcard2 f
  ∙ hcard2-structure-independent (PF2→PiFinite2 f) g
