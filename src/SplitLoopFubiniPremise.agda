{-# OPTIONS --cubical --safe #-}
module SplitLoopFubiniPremise where

-- Explicit, concrete Fubini premise for the actual LoopLift family.  The
-- abstract declaration proves agreement with the existing theorem once, then
-- exposes only the small intrinsic interface to downstream compositions.

open import Cubical.Foundations.Prelude
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
import FiniteHomSpaces as FH
import FiniteSetGroupoidFubini as FSF
import FiniteSetFubiniMass as FSM

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c))
  (b : B) (x : P b) where

  abstract
    intrinsic-loop-fubini : FSF.FiniteSetFubiniStatement
      (PiFinite2.finite-loop-groupoids base-fin b)
      (FH.LoopLift base-fin P fiber-fin b x)
    intrinsic-loop-fubini = FSM.finite-set-groupoid-fubini
      (PiFinite2.finite-loop-groupoids base-fin b)
      (FH.LoopLift base-fin P fiber-fin b x)
