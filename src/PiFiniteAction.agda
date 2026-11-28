{-# OPTIONS --cubical --safe #-}
module PiFiniteAction where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Algebra.Group.Base
import Cubical.HITs.GroupoidQuotients as GQ
open import ActionGroupoid using (Action; ActionQuotient; orbit;
  actionTrans; actionQuotient-isGroupoid)
open import ActionPaths using (path-transporter-equiv)
open import FiniteTransporters using (transporter-finite)
open import FiniteOrbits using (components-finite)
open import FiniteGroupoid public using (PiFiniteGroupoid)

module _ {ℓG ℓS : Level} {G : Group ℓG} {S : Type ℓS}
         (α : Action G S) (gFin : isFinSet ⟨ G ⟩) (sFin : isFinSet S) where
  quotient-paths-finite : (q r : ActionQuotient α) → isFinSet (q ≡ r)
  quotient-paths-finite = GQ.elimProp2 (actionTrans α)
    (λ q r → isPropIsFinSet)
    (λ x y → EquivPresIsFinSet
      (invEquiv (path-transporter-equiv α (isFinSet→isSet sFin) x y))
      (transporter-finite α gFin sFin x y))
  action-pi-finite : PiFiniteGroupoid (ActionQuotient α)
  PiFiniteGroupoid.groupoid action-pi-finite = actionQuotient-isGroupoid α
  PiFiniteGroupoid.finite-components action-pi-finite = components-finite α gFin sFin
  PiFiniteGroupoid.finite-loops action-pi-finite q = quotient-paths-finite q q
-- This structural result does not assert the numerical mass formula.
