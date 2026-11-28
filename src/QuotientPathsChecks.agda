{-# OPTIONS --cubical --safe #-}
module QuotientPathsChecks where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isFinSetUnit)
open import ActionGroupoid using (ActionQuotient; orbit)
open import ActionPaths using (path-transporter-equiv)
open import FreeAction using (C₂; regular)
open import QuotientChecks using (trivial₂; trivial-stabilizer-iso; free-stabilizer-iso)
open import PiFiniteAction using (quotient-paths-finite)
open import FiniteDescent using (cardOf-equiv)

trivial-action-loops≃Bool : (orbit trivial₂ false ≡ orbit trivial₂ false) ≃ Bool
trivial-action-loops≃Bool = compEquiv
  (path-transporter-equiv trivial₂ isSetBool false false)
  (isoToEquiv trivial-stabilizer-iso)
free-action-loops≃Unit :
  (orbit (regular C₂) false ≡ orbit (regular C₂) false) ≃ Unit
free-action-loops≃Unit = compEquiv
  (path-transporter-equiv (regular C₂) isSetBool false false)
  (isoToEquiv free-stabilizer-iso)

trivial-action-quotient-not-set : isSet (ActionQuotient trivial₂) → ⊥
trivial-action-quotient-not-set h = false≢true
  (isOfHLevelRespectEquiv 1 trivial-action-loops≃Bool
    (h (orbit trivial₂ false) (orbit trivial₂ false)) false true)
actual-trivial-loop-count : fst (quotient-paths-finite trivial₂
  isFinSetBool isFinSetBool (orbit trivial₂ false) (orbit trivial₂ false)) ≡ 2
actual-trivial-loop-count = cardOf-equiv trivial-action-loops≃Bool
  (quotient-paths-finite trivial₂ isFinSetBool isFinSetBool
    (orbit trivial₂ false) (orbit trivial₂ false)) isFinSetBool
actual-free-loop-count : fst (quotient-paths-finite (regular C₂)
  isFinSetBool isFinSetBool (orbit (regular C₂) false) (orbit (regular C₂) false)) ≡ 1
actual-free-loop-count = cardOf-equiv free-action-loops≃Unit
  (quotient-paths-finite (regular C₂) isFinSetBool isFinSetBool
    (orbit (regular C₂) false) (orbit (regular C₂) false)) isFinSetUnit
-- Actual quotient path spaces, not only an analogous torsor model, are tested.
