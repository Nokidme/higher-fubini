{-# OPTIONS --cubical --safe #-}
module HCardArbitraryTotalWitness where

open import Cubical.Foundations.Prelude
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
import FiniteHomSpaces as FH
import FiniteSetGroupoidFubini as FSF
open import HCardOpaqueEquivalence using (hcard-equivalence-opaque)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (b : B) → PiFiniteGroupoid (P b))
  (b : B) (x : P b) where

  -- No canonical total-loop record occurs here.  The conclusion applies to
  -- every supplied Pi-finite structure on the actual total loop space.
  abstract
    literal-loop-lift-hcard-to-arbitrary-total :
      (total-fin : PiFiniteGroupoid (Path (Σ B P) (b , x) (b , x)))
      → hcard (FSF.total-pi-finite
          (PiFinite2.finite-loop-groupoids base-fin b)
          (FH.LoopLift base-fin P fiber-fin b x))
        ≡ hcard total-fin
    literal-loop-lift-hcard-to-arbitrary-total total-fin =
      hcard-equivalence-opaque
        {X = Σ[ p ∈ (b ≡ b) ] (subst P p x ≡ x)}
        {Y = Path (Σ B P) (b , x) (b , x)}
        (FH.loop-data≃total-loop base-fin P fiber-fin b x)
        (FSF.total-pi-finite
          (PiFinite2.finite-loop-groupoids base-fin b)
          (FH.LoopLift base-fin P fiber-fin b x))
        total-fin
