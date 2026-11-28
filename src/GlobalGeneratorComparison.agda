{-# OPTIONS --cubical --safe #-}
module GlobalGeneratorComparison where

-- The three paths in the generator comparison are deliberately named and
-- opaque.  In particular the actual finite-2-type's constructor beta is not
-- reduced while checking an orbit descent or finite sum.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Rationals.Base using (ℚ)
open import Cubical.Data.Rationals.Properties using (_·_)
import Cubical.HITs.SetTruncation as ST
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (component-weight2; point-weight2)
open import GlobalComponentWeightBeta using (component-weight2-constructor-β)

abstract
  generator-component-to-point : {ℓ : Level} {X : Type ℓ}
    → (fin : PiFinite2 X) (x : X)
    → component-weight2 fin ST.∣ x ∣₂ ≡ point-weight2 fin x
  generator-component-to-point = component-weight2-constructor-β

  generator-point-to-local : {ℓ : Level} {X : Type ℓ}
    → (fin : PiFinite2 X) (x : X) (d o h : ℚ)
    → point-weight2 fin x ≡ d · (o · h)
    → point-weight2 fin x ≡ d · (o · h)
  generator-point-to-local fin x d o h p = p

  generator-weight-change : (d o v h : ℚ) → v ≡ h
    → d · (o · h) ≡ d · (o · v)
  generator-weight-change d o v h p = cong (λ z → d · (o · z)) (sym p)

  generator-component-comparison : {ℓ : Level} {X : Type ℓ}
    → (fin : PiFinite2 X) (x : X) (d o v h : ℚ)
    → point-weight2 fin x ≡ d · (o · h)
    → v ≡ h
    → component-weight2 fin ST.∣ x ∣₂ ≡ d · (o · v)
  generator-component-comparison fin x d o v h local descended =
    generator-component-to-point fin x
    ∙ generator-point-to-local fin x d o h local
    ∙ generator-weight-change d o v h descended
