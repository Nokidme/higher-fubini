{-# OPTIONS --cubical --safe #-}
module GeneralMassChecks where

open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isFinSetUnit)
open import Cubical.Data.FinSet.Constructors using (isFinSet⊎)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
open import Cubical.Data.Rationals.Base using (ℚ; [_/_])
import Cubical.HITs.SetQuotients as SQ
open import ActionGroupoid using (Action; act; act-id; act-comp)
open import FreeAction using (C₂; regular)
open import PiFiniteAction using (action-pi-finite)
open import GroupoidCardinality using (hcard)
open import ActionMass using (action-mass)

-- A free C₂ pair plus a fixed point: two orbits, different stabilizer sizes.
-- The expected intrinsic mass is 1 + 1/2 = 3/2, NOT the orbit count 2.
mixed-action : Action C₂ (Bool ⊎ Unit)
act mixed-action g (inl b) = inl (act (regular C₂) g b)
act mixed-action g (inr t) = inr t
act-id mixed-action (inl b) = cong inl (act-id (regular C₂) b)
act-id mixed-action (inr t) = refl
act-comp mixed-action g h (inl b) = cong inl (act-comp (regular C₂) g h b)
act-comp mixed-action g h (inr t) = refl

mixed-finite : isFinSet (Bool ⊎ Unit)
mixed-finite = isFinSet⊎ (Bool , isFinSetBool) (Unit , isFinSetUnit)

three-halves : ℚ
three-halves = [ pos 3 / (1+ 1) ]

mixed-action-mass : hcard (action-pi-finite mixed-action isFinSetBool mixed-finite)
  ≡ three-halves
mixed-action-mass = action-mass mixed-action isFinSetBool mixed-finite
  ∙ SQ.eq/ _ _ refl

-- Acceptance depends on the separately checked general ActionMass theorem.
