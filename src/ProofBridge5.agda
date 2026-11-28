{-# OPTIONS --cubical --safe #-}
module ProofBridge5 where

-- Certified split interfaces toward the unrestricted higher fibration theorem.
-- The full theorem is NOT asserted by this entry point. In particular,
-- local-weight-from-constructed-loop-mass keeps its actual loop-mass
-- equality as an explicit mathematical premise.
open import QuantitativeFubini public
open import SplitStructureComparison public
open import SplitBaseScalar public
open import SplitWeightArithmeticOnly public
open import SplitWeightOrbitOnly public
open import SplitWeightComposeOnly public
open import SplitLocalFromActualMass public
open import SplitLoopFubiniPremise public
open import SplitLoopEndpointConversion public
open import SplitLoopOpaqueFubini public
open import SplitGeneratorDescent public
open import SplitEquivalenceBeta public
open import SplitOrbitComparison public
open import SplitRationalPaths public
open import SplitDescendedWeightBeta public
