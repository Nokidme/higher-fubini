{-# OPTIONS --cubical --safe #-}
module SplitLoopOpaqueFubini where

-- FiniteSetFubiniMass exports a transparent large cubical proof.  This
-- generic wrapper checks its agreement once, but keeps only its theorem type
-- available to concrete higher-fibration uses.

open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Base using (FinSet)
open import FiniteGroupoid using (PiFiniteGroupoid)
import FiniteSetGroupoidFubini as FSF
import FiniteSetFubiniMass as FSM

abstract
  opaque-finite-set-groupoid-fubini : {ℓ : Level} {X : Type ℓ}
    → (Xfin : PiFiniteGroupoid X) (F : X → FinSet ℓ)
    → FSF.FiniteSetFubiniStatement Xfin F
  opaque-finite-set-groupoid-fubini Xfin F =
    FSM.finite-set-groupoid-fubini Xfin F
