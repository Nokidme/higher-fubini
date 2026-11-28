{-# OPTIONS --cubical --safe #-}
module GenericGeometryBridges where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import GenericFinite
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2; piFiniteGroupoid-isProp; piFinite2-isProp)

private
  variable
    ℓ : Level
    X : Type ℓ

PF1→PiFiniteGroupoid : PF 1 X → PiFiniteGroupoid X
PiFiniteGroupoid.groupoid (PF1→PiFiniteGroupoid finite) = PF-level {n = 1} finite
PiFiniteGroupoid.finite-components (PF1→PiFiniteGroupoid finite) =
  PF-components {n = 1} finite
PiFiniteGroupoid.finite-loops (PF1→PiFiniteGroupoid finite) = PF-loop {n = 0} finite

PiFiniteGroupoid→PF1 : PiFiniteGroupoid X → PF 1 X
PiFiniteGroupoid→PF1 finite = PiFiniteGroupoid.groupoid finite ,
  (PiFiniteGroupoid.finite-components finite , PiFiniteGroupoid.finite-loops finite)

PF1≃PiFiniteGroupoid : PF 1 X ≃ PiFiniteGroupoid X
PF1≃PiFiniteGroupoid = isoToEquiv (iso
  PF1→PiFiniteGroupoid PiFiniteGroupoid→PF1
  (λ finite → piFiniteGroupoid-isProp _ finite)
  (λ finite → PF-isProp 1 _ finite))

PF2→PiFinite2 : PF 2 X → PiFinite2 X
PiFinite2.two-type (PF2→PiFinite2 finite) = PF-level {n = 2} finite
PiFinite2.finite-components (PF2→PiFinite2 finite) = PF-components {n = 2} finite
PiFinite2.finite-loop-groupoids (PF2→PiFinite2 finite) x =
  PF1→PiFiniteGroupoid (PF-loop {n = 1} finite x)

PiFinite2→PF2 : PiFinite2 X → PF 2 X
PiFinite2→PF2 finite = PiFinite2.two-type finite ,
  (PiFinite2.finite-components finite ,
   λ x → PiFiniteGroupoid→PF1 (PiFinite2.finite-loop-groupoids finite x))

PF2≃PiFinite2 : PF 2 X ≃ PiFinite2 X
PF2≃PiFinite2 = isoToEquiv (iso PF2→PiFinite2 PiFinite2→PF2
  (λ finite → piFinite2-isProp _ finite)
  (λ finite → PF-isProp 2 _ finite))
