{-# OPTIONS --cubical --safe #-}
module NumericalMassChecks where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isFinSetUnit)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
open import Cubical.Data.Rationals.Base using (ℚ; [_/_])
open import Cubical.Data.Rationals.Properties using (_+_; +IdR)
import Cubical.HITs.SetQuotients as SQ
open import FreeAction using (C₂; regular; regular-quotient-contractible)
open import PiFiniteAction using (action-pi-finite)
open import GroupoidCardinality using (hcard)
open import BasicCardinality using (one; hcard-contractible)
open import TrivialMass using (trivial-action; trivial-hcard-repeat)

half : ℚ
half = [ pos 1 / (1+ 1) ]
half-plus-half : half + half ≡ one
half-plus-half = SQ.eq/ _ _ refl

-- An arbitrary finite group's regular-action quotient has intrinsic mass 1.
regular-action-mass : {ℓ : Level} (G : Group ℓ) (gFin : isFinSet ⟨ G ⟩)
  → hcard (action-pi-finite (regular G) gFin gFin) ≡ one
regular-action-mass G gFin = hcard-contractible
  (action-pi-finite (regular G) gFin gFin) (regular-quotient-contractible G)

-- One point retaining its C₂ automorphisms: actual mass is 1/2, not 1.
C₂-point-mass : hcard (action-pi-finite (trivial-action C₂ Unit)
  isFinSetBool isFinSetUnit) ≡ half
C₂-point-mass = trivial-hcard-repeat C₂ isFinSetBool isFinSetUnit ∙ +IdR half

-- Two fixed points: sum of two 1/2 components = 1, not the orbit count 2.
C₂-two-fixed-mass : hcard (action-pi-finite (trivial-action C₂ Bool)
  isFinSetBool isFinSetBool) ≡ one
C₂-two-fixed-mass = trivial-hcard-repeat C₂ isFinSetBool isFinSetBool
  ∙ cong (half +_) (+IdR half) ∙ half-plus-half

C₂-free-mass : hcard (action-pi-finite (regular C₂)
  isFinSetBool isFinSetBool) ≡ one
C₂-free-mass = regular-action-mass C₂ isFinSetBool
