{-# OPTIONS --cubical --safe #-}
module GenericUnitArithmetic where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_)
open import Cubical.Data.Rationals.Base using (ℚ)
import Cubical.Data.Rationals.Properties as Rat
open import GenericRational using (qone; natℚ; inverse-unique)
open import LocalWeightArithmetic using (one-positive)
open import RationalReciprocal using (reciprocal-ratios)
import RationalCounting as RC

nat-reciprocal-unit : (n : ℕ) (np : n > 0)
  → Rat._·_ (natℚ n) (RC.r 1 n np) ≡ qone
nat-reciprocal-unit n np = reciprocal-ratios n 1 np one-positive

product-inverse-unit : (q r qi ri : ℚ)
  → Rat._·_ q qi ≡ qone → Rat._·_ r ri ≡ qone
  → Rat._·_ (Rat._·_ q r) (Rat._·_ qi ri) ≡ qone
product-inverse-unit q r qi ri qr rr =
  Rat.·Assoc (Rat._·_ q r) qi ri
  ∙ cong (λ z → Rat._·_ z ri)
    (sym (Rat.·Assoc q r qi)
     ∙ cong (Rat._·_ q) (Rat.·Comm r qi)
     ∙ Rat.·Assoc q qi r
     ∙ cong (λ z → Rat._·_ z r) qr
     ∙ Rat.·IdL r)
  ∙ rr

-- Inverse of (s*K)*a, expressed in the orbit-assembly order D*(1/s*F).
loop-mass-inverse : (m w s K a D sr F : ℚ)
  → m ≡ Rat._·_ (Rat._·_ s K) a
  → Rat._·_ m w ≡ qone
  → Rat._·_ s sr ≡ qone
  → Rat._·_ K F ≡ qone
  → Rat._·_ a D ≡ qone
  → w ≡ Rat._·_ D (Rat._·_ sr F)
loop-mass-inverse m w s K a D sr F mass mw ss KF aD =
  inverse-unique m w (Rat._·_ D (Rat._·_ sr F)) mw
    (cong (λ z → Rat._·_ z (Rat._·_ D (Rat._·_ sr F))) mass
     ∙ cong (Rat._·_ (Rat._·_ (Rat._·_ s K) a)) (Rat.·Comm D (Rat._·_ sr F))
     ∙ product-inverse-unit (Rat._·_ s K) a (Rat._·_ sr F) D
         (product-inverse-unit s K sr F ss KF) aD)

base-scalar-inverse : (m w d a D dr : ℚ)
  → m ≡ Rat._·_ d a
  → Rat._·_ m w ≡ qone
  → Rat._·_ d dr ≡ qone
  → Rat._·_ a D ≡ qone
  → Rat._·_ D dr ≡ w
base-scalar-inverse m w d a D dr mass mw dd aD =
  sym (inverse-unique m w (Rat._·_ D dr) mw
    (cong (λ z → Rat._·_ z (Rat._·_ D dr)) mass
     ∙ cong (Rat._·_ (Rat._·_ d a)) (Rat.·Comm D dr)
     ∙ product-inverse-unit d a dr D dd aD))
