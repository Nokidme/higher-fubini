{-# OPTIONS --cubical --safe #-}
module WeightedOrbitChecks where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; _⊕_)
open import Cubical.Data.Bool.Properties using (⊕-assoc)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isFinSetUnit)
open import Cubical.Data.FinSet.Constructors using (isFinSet⊎)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
open import Cubical.Data.Rationals.Base using (ℚ; [_/_])
open import Cubical.Data.Rationals.Properties using (_+_; _·_)
import Cubical.HITs.SetQuotients as SQ
open import ActionGroupoid using (Action; act; act-id; act-comp)
open import FreeAction using (C₂)
open import ActionWeights using (orbit-weight)
import FiniteOrbits as FO
open import OpaqueRationalSums using (qsum; qsum-coproduct; qsum-singleton)
open import WeightedSumLaws using (qsum-constant)
open import WeightedOrbitMass

Three : Type₀
Three = Bool ⊎ Unit
three-finite : isFinSet Three
three-finite = isFinSet⊎ (Bool , isFinSetBool) (Unit , isFinSetUnit)

-- The two Bool points form a free orbit; the Unit point is fixed.
mixed-action : Action C₂ Three
act mixed-action g (inl b) = inl (g ⊕ b)
act mixed-action g (inr tt) = inr tt
act-id mixed-action (inl b) = refl
act-id mixed-action (inr tt) = refl
act-comp mixed-action g h (inl b) = cong inl (sym (⊕-assoc g h b))
act-comp mixed-action g h (inr tt) = refl

private
  two : ℚ
  two = [ pos 2 / (1+ 0) ]
  six : ℚ
  six = [ pos 6 / (1+ 0) ]
  ten : ℚ
  ten = [ pos 10 / (1+ 0) ]
  half : ℚ
  half = [ pos 1 / (1+ 1) ]

state-weight : Three → ℚ
state-weight (inl _) = two
state-weight (inr _) = six

weight-invariant : (g : Bool) (s : Three)
  → state-weight (act mixed-action g s) ≡ state-weight s
weight-invariant g (inl b) = refl
weight-invariant g (inr tt) = refl

private
  O = FO.OrbitSet mixed-action isFinSetBool three-finite
  of = FO.orbits-finite mixed-action isFinSetBool three-finite
  v = descended-weight mixed-action isFinSetBool three-finite state-weight weight-invariant

state-weight-total : qsum (Three , three-finite) state-weight ≡ ten
state-weight-total = qsum-coproduct (Bool , isFinSetBool) (Unit , isFinSetUnit) state-weight
  ∙ cong₂ _+_ (qsum-constant (Bool , isFinSetBool) two)
      (qsum-singleton (Unit , isFinSetUnit) isContrUnit (λ _ → six))
  ∙ SQ.eq/ _ _ refl

five : ℚ
five = [ pos 5 / (1+ 0) ]

-- Weighted orbit mass is 2/1 + 6/2 = 5, not the orbit count 2,
-- unweighted mass 3/2, or total raw state weight 10.
mixed-weighted-mass :
  qsum (O , of) (λ o → orbit-weight mixed-action isFinSetBool three-finite o · v o)
    ≡ five
mixed-weighted-mass = invariant-weighted-orbit-mass
  mixed-action isFinSetBool three-finite state-weight weight-invariant
  ∙ cong (half ·_) state-weight-total
  ∙ SQ.eq/ _ _ refl
