{-# OPTIONS --cubical --safe #-}
module HomotopyCardinality where

-- Milestone 4: intrinsic homotopy cardinality and the general finite-action
-- mass formula. These are formalized known identities, not a novelty claim.
-- The higher fibration theorem over finite 2-types remains UNPROVED.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.FinSet.Properties using (isFinSetBool)
open import Outgoing public
open import FiniteDescent public
open import C2Examples public
import ActionGroupoid
open import FreeAction public using (free-C₂-contractible)
import FiniteTransporters
open import FiniteOrbits public using (components-equiv-orbits; components-finite)
import QuotientChecks
open import ActionPaths public using (path-transporter-equiv)
open import PiFiniteAction public using (action-pi-finite; quotient-paths-finite)
open import QuotientPathsChecks public using
  (trivial-action-loops≃Bool; free-action-loops≃Unit;
   trivial-action-quotient-not-set; actual-trivial-loop-count; actual-free-loop-count)
import FiniteSums
import BigSumReindex
open import GroupoidCardinality public using
  (hcard; hcard-structure-independent; hcard-equivalence-invariant)
open import ActionWeights public using (hcard-as-orbit-sum; represented-weight)
import FiniteEvaluation
open import OrbitStabilizer public using (orbit-stabilizer-count)
import FiniteFubini
import RationalCoproduct
import RationalCounting
open import TrivialMass public using (trivial-action-mass; trivial-hcard-repeat)
open import BasicCardinality public using (hcard-empty; hcard-contractible)
open import NumericalMassChecks public using
  (C₂-point-mass; C₂-two-fixed-mass; C₂-free-mass; regular-action-mass)
open import EmptyActionMass public using (empty-action-mass; C₂-empty-mass)
import OpaqueRationalSums
open import RationalFiniteSum public using (rationalize-finite-sum)
open import ActionMass public using (action-mass)
open import GeneralMassChecks public using (mixed-action-mass; three-halves)

-- Infer Type: action-mass, rationalize-finite-sum, mixed-action-mass,
-- orbit-stabilizer-count, hcard-equivalence-invariant.
-- Compute: fst loop-is-finite (2), retained from the earlier milestone.
-- Computation warnings concern reduction through transports, not holes.
-- Experimental drafts and disposable diagnostic modules are NOT imported.
