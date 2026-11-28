{-# OPTIONS --cubical --safe #-}
module FibrationReduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Rationals.Base using (isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2; piFinite2-isProp)
open import TwoCardinality using (hcard2; hcard2-structure-independent)
import FibrationProblem as Original
open import TotalPiFinite2

module _ {ℓ : Level} {B : Type ℓ} (base-finite : PiFinite2 B)
  (basepoint : B) (connected : isContr ST.∥ B ∥₂)
  (P : B → Type ℓ) (fiber-finite : (b : B) → PiFiniteGroupoid (P b)) where

  constructed-total-finite : PiFinite2 (Σ B P)
  constructed-total-finite = total-pi-finite2 base-finite P fiber-finite basepoint connected

  -- A remaining goal TYPE, not a theorem or a postulate.
  RemainingCardinalityIdentity : Type ℓ-zero
  RemainingCardinalityIdentity = hcard2 constructed-total-finite
    ≡ Rat._·_ (hcard (fiber-finite basepoint)) (hcard2 base-finite)

  finish-fibration : RemainingCardinalityIdentity
    → Original.FibrationConclusion base-finite basepoint connected P fiber-finite
  finish-fibration equality = constructed-total-finite , equality

  extract-remaining-identity :
    Original.FibrationConclusion base-finite basepoint connected P fiber-finite
    → RemainingCardinalityIdentity
  extract-remaining-identity (other-finite , equality) =
    hcard2-structure-independent constructed-total-finite other-finite ∙ equality

  -- This is an equivalence OF THE GOAL TYPES. It does not inhabit either.
  original-goal≃remaining-cardinality :
    Original.FibrationConclusion base-finite basepoint connected P fiber-finite
      ≃ RemainingCardinalityIdentity
  original-goal≃remaining-cardinality = propBiimpl→Equiv
    (isPropΣ piFinite2-isProp (λ _ → isSetℚ _ _))
    (isSetℚ _ _)
    extract-remaining-identity finish-fibration
