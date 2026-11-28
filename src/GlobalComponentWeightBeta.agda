{-# OPTIONS --cubical --safe #-}
module GlobalComponentWeightBeta where

-- Keep the set-truncation constructor beta outside the global assembly's
-- elaboration context.  This is the original intrinsic beta theorem, not an
-- additional premise.
open import Cubical.Foundations.Prelude
import Cubical.HITs.SetTruncation as ST
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (component-weight2; point-weight2)
import TwoCardinality as TC

abstract
  component-weight2-constructor-β : {ℓ : Level} {X : Type ℓ}
    → (fin : PiFinite2 X) (x : X)
    → component-weight2 fin ST.∣ x ∣₂ ≡ point-weight2 fin x
  component-weight2-constructor-β fin x = TC.component-weight2-β fin x
