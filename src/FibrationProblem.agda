{-# OPTIONS --cubical --safe #-}
module FibrationProblem where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.Rationals.Properties as Rat
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard)
open import TwoFinite
open import TwoCardinality using (hcard2)

module _ {ℓ : Level} {B : Type ℓ} (base-finite : PiFinite2 B)
  (basepoint : B) (base-connected : isContr ST.∥ B ∥₂)
  (P : B → Type ℓ) (fiber-finite : (b : B) → PiFiniteGroupoid (P b)) where

  -- The unrestricted truncation part is proved. Finiteness is not inferred
  -- just from this h-level theorem.
  total-is2Groupoid : is2Groupoid (Σ B P)
  total-is2Groupoid = isOfHLevelΣ 4 (PiFinite2.two-type base-finite)
    (λ b → isGroupoid→is2Groupoid (PiFiniteGroupoid.groupoid (fiber-finite b)))

  -- A checked TYPE expressing the research goal, NOT an inhabitant or axiom.
  -- Supplying finiteness of the total space is part of the desired conclusion.
  FibrationConclusion : Type ℓ
  FibrationConclusion = Σ[ total-finite ∈ PiFinite2 (Σ B P) ]
    (hcard2 total-finite
      ≡ Rat._·_ (hcard (fiber-finite basepoint)) (hcard2 base-finite))

-- No unrestricted theorem inhabiting FibrationConclusion is asserted here.
