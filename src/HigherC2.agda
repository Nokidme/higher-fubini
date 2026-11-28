{-# OPTIONS --cubical --safe #-}
module HigherC2 where

-- The higher test space is K(C₂,2), where C₂ is Bool under xor.
-- This module supplies only structural finiteness data and proven finite-set
-- witnesses; it neither assumes a cardinality nor proves an hcard formula.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using
  (EquivPresIsFinSet; isFinSetBool; isContr→isFinSet)
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1)
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM→Prop)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import FiniteGroupoid
open import TwoFinite
open import HigherC2Core public

-- The installed connectivity theorem says K(C₂,2) is 3-connected in the
-- library indexing.  Lower it to level 2 and transport it across the standard
-- SetTruncation/hLevelTrunc-2 isomorphism.
K₂-components-contractible : isContr ST.∥ K₂ ∥₂
K₂-components-contractible =
  isOfHLevelRetractFromIso 0 setTruncTrunc2Iso
    (isConnectedSubtr 2 1 (isConnectedEM {G' = C₂} 2))

K₂-components-finite : isFinSet ST.∥ K₂ ∥₂
K₂-components-finite = isContr→isFinSet K₂-components-contractible

K₂-component-count : fst K₂-components-finite ≡ 1
K₂-component-count = isContr→card≡1
  (_ , K₂-components-finite) K₂-components-contractible

-- The base loop space is K(C₂,1), hence its set of components is contractible.
base-loop-components-contractible : isContr ST.∥ ΩK₂ ∥₂
base-loop-components-contractible = isOfHLevelRespectEquiv 0
  (isoToEquiv (ST.setTruncIso (equivToIso K1≃ΩK2)))
  (isOfHLevelRetractFromIso 0 setTruncTrunc2Iso
    (isConnectedSubtr 2 0 (isConnectedEM {G' = C₂} 1)))

base-loop-components-finite : isFinSet ST.∥ ΩK₂ ∥₂
base-loop-components-finite =
  isContr→isFinSet base-loop-components-contractible

base-loop-component-count : fst base-loop-components-finite ≡ 1
base-loop-component-count = isContr→card≡1
  (_ , base-loop-components-finite) base-loop-components-contractible

-- This is a concrete finite witness transported along the actual composite
-- Bool ≃ Ω²K₂ constructed from the two installed EM loop equivalences.
base-doubleloops-finite : isFinSet Ω²K₂
base-doubleloops-finite = EquivPresIsFinSet C₂≃Ω²K2 isFinSetBool

base-doubleloop-count : fst base-doubleloops-finite ≡ 2
base-doubleloop-count = refl

-- Translation in the loop space transports the base double-loop witness to
-- every loop p; nothing about its cardinality is assumed.
double-loop-translation : (p : ΩK₂) → Ω²K₂ ≃ (p ≡ p)
double-loop-translation p = compEquiv
  (congEquiv {x = refl {x = base}} {y = refl} (compPathlEquiv p))
  (pathToEquiv (λ i → rUnit p (~ i) ≡ rUnit p (~ i)))

base-loop-groupoid-finite : PiFiniteGroupoid ΩK₂
PiFiniteGroupoid.groupoid base-loop-groupoid-finite =
  K₂-is2Groupoid base base
PiFiniteGroupoid.finite-components base-loop-groupoid-finite =
  base-loop-components-finite
PiFiniteGroupoid.finite-loops base-loop-groupoid-finite p =
  EquivPresIsFinSet (double-loop-translation p) base-doubleloops-finite

-- Proposition elimination for the installed EM construction propagates the
-- base loop-groupoid witness to every point without selecting paths from a
-- mere connectedness statement.
K₂-loop-groupoids : (x : K₂) → PiFiniteGroupoid (x ≡ x)
K₂-loop-groupoids = EM→Prop C₂ 1
  (λ x → piFiniteGroupoid-isProp)
  base-loop-groupoid-finite

K₂-finite : PiFinite2 K₂
PiFinite2.two-type K₂-finite = K₂-is2Groupoid
PiFinite2.finite-components K₂-finite = K₂-components-finite
PiFinite2.finite-loop-groupoids K₂-finite = K₂-loop-groupoids

-- Compact public interface for cardinality and fibration clients.
B : Type ℓ-zero
B = K₂

b0 : B
b0 = base

B-is2Groupoid : is2Groupoid B
B-is2Groupoid = K₂-is2Groupoid

componentscontr : isContr ST.∥ B ∥₂
componentscontr = K₂-components-contractible

loopscomponentscontr : isContr ST.∥ b0 ≡ b0 ∥₂
loopscomponentscontr = base-loop-components-contractible

doubleloops≃Bool : ((refl {x = b0}) ≡ refl) ≃ Bool
doubleloops≃Bool = invEquiv C₂≃Ω²K2

base-loop-finite : PiFiniteGroupoid (b0 ≡ b0)
base-loop-finite = base-loop-groupoid-finite

wholePiFinite2 : PiFinite2 B
wholePiFinite2 = K₂-finite
