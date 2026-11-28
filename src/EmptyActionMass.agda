{-# OPTIONS --cubical --safe #-}
module EmptyActionMass where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isDecProp→isFinSet)
open import Cubical.Relation.Nullary using (no)
import Cubical.HITs.GroupoidQuotients as GQ
open import ActionGroupoid using (Action; actionTrans)
open import PiFiniteAction using (action-pi-finite)
open import GroupoidCardinality using (hcard)
open import BasicCardinality using (hcard-empty; zeroQ)
open import TrivialMass using (trivial-action)
open import FreeAction using (C₂)

empty-action-mass : {ℓG ℓS : Level} {G : Group ℓG} {S : Type ℓS}
  (α : Action G S) (gFin : isFinSet ⟨ G ⟩) (sFin : isFinSet S)
  → (S → ⊥) → hcard (action-pi-finite α gFin sFin) ≡ zeroQ
empty-action-mass α gFin sFin notS = hcard-empty (action-pi-finite α gFin sFin)
  (GQ.elimProp (actionTrans α) (λ _ → isProp⊥) notS)

empty-finite : isFinSet ⊥
empty-finite = isDecProp→isFinSet isProp⊥ (no (λ x → x))
C₂-empty-mass : hcard (action-pi-finite (trivial-action C₂ ⊥)
  isFinSetBool empty-finite) ≡ zeroQ
C₂-empty-mass = empty-action-mass (trivial-action C₂ ⊥)
  isFinSetBool empty-finite (λ x → x)
