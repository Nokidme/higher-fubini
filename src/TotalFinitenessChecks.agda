{-# OPTIONS --cubical --safe #-}
module TotalFinitenessChecks where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
open import Cubical.Data.FinSet.Properties using (isFinSetBool)
import Cubical.HITs.PropositionalTruncation as PT
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (hcard2)
open import PathFibration using (hcard2-contractible)
open import RationalReciprocal using (one)
open import HigherC2 using (K₂; base; K₂-finite; K₂-components-contractible)
open import MonodromyChecks using (bool-groupoid)
open import TotalComponentChecks using (higher-total-components≃Bool)
open import PathFamily using (path-fiber-finite)
open import TotalPiFinite2

private
  P : K₂ → Type₀
  P _ = Bool
  pf : (b : K₂) → PiFiniteGroupoid (P b)
  pf _ = bool-groupoid
  Q : K₂ → Type₀
  Q b = base ≡ b
  qf : (b : K₂) → PiFiniteGroupoid (Q b)
  qf = path-fiber-finite K₂-finite K₂-components-contractible base

-- This total is not connected: the new theorem supplies its actual finite
-- loop groupoids, not just the previously known component count.
higher-bool-total-finite : PiFinite2 (Σ K₂ P)
higher-bool-total-finite = total-pi-finite2 K₂-finite P pf base K₂-components-contractible

higher-bool-total-has-two-components :
  fst (PiFinite2.finite-components higher-bool-total-finite) ≡ 2
higher-bool-total-has-two-components = cardEquiv
  (_ , PiFinite2.finite-components higher-bool-total-finite)
  (Bool , isFinSetBool) PT.∣ higher-total-components≃Bool ∣₁

-- This finiteness witness is obtained by the unrestricted closure theorem,
-- not by simply defining it to be the known contractible witness.
higher-path-total-finite : PiFinite2 (Σ K₂ Q)
higher-path-total-finite = total-pi-finite2 K₂-finite Q qf base K₂-components-contractible

higher-path-total-cardinality-one : hcard2 higher-path-total-finite ≡ one
higher-path-total-cardinality-one = hcard2-contractible higher-path-total-finite (isContrSingl base)
