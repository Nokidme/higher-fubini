{-# OPTIONS --cubical --safe #-}
module LoopImageChecks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (true≢false; notEquiv)
open import Cubical.Data.Empty using (⊥)
import Cubical.HITs.PropositionalTruncation as PT
open import C2Examples using (TwoTorsors; base₂; negationLoop)
open import LoopLiftImage

-- Genuine univalent two-element torsors, not a fabricated constant action.
-- The underlying carrier is a small fiber over a base in Type1.
TorsorCarrier : TwoTorsors → Type₀
TorsorCarrier = fst

identity-loop-in-image : TotalLoopImage TorsorCarrier base₂ false refl
identity-loop-in-image = PT.∣ refl , refl ∣₁

negation-has-no-lift : LoopLift TorsorCarrier base₂ false negationLoop → ⊥
negation-has-no-lift h = true≢false (sym (uaβ notEquiv false) ∙ h)

negation-not-in-total-loop-image : TotalLoopImage TorsorCarrier base₂ false negationLoop → ⊥
negation-not-in-total-loop-image h = PT.rec (λ ()) negation-has-no-lift
  (equivFun (total-loop-image≃mere-lift TorsorCarrier base₂ false negationLoop) h)

negation-does-not-fix-component : FixedComponent TorsorCarrier base₂ false negationLoop → ⊥
negation-does-not-fix-component h = negation-not-in-total-loop-image
  (invEq (total-loop-image≃fixed-component TorsorCarrier base₂ false negationLoop) h)
