{-# OPTIONS --cubical --safe #-}
module FiniteTotalComponents where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
open import ActionGroupoid using (act)
import ComponentOrbits as CO
import FiniteOrbits as FO
open import MonodromyAction

module _ {ℓ : Level} {B : Type ℓ} (base-finite : PiFinite2 B)
  (b₀ : B) (connected : isContr ST.∥ B ∥₂) (P : B → Type ℓ)
  (fiber-finite : (b : B) → PiFiniteGroupoid (P b)) where

  private
    α = component-action P fiber-finite b₀
    gf = fundamental-group-finite P fiber-finite b₀ base-finite
    sf = PiFiniteGroupoid.finite-components (fiber-finite b₀)
    RawOrbit = CO.Orbit b₀ connected P

  MonodromyOrbit : Type ℓ
  MonodromyOrbit = FO.OrbitSet α gf sf

  private
    raw-to-finite : RawOrbit → MonodromyOrbit
    raw-to-finite = SQ.rec SQ.squash/ SQ.[_]
      (λ x y → PT.rec (SQ.squash/ _ _)
        (λ { (p , h) → SQ.eq/ x y PT.∣ ST.∣ sym p ∣₂ , h ∣₁ }))

    class-to-raw-relation : (x y : ST.∥ P b₀ ∥₂) (g : LoopClasses b₀)
      → act α g x ≡ y → CO.OrbitRel b₀ connected P x y
    class-to-raw-relation x y = ST.elim
      (λ g → isSetΠ (λ _ → isProp→isSet PT.isPropPropTrunc))
      (λ p h → PT.∣ sym p , h ∣₁)

    finite-to-raw : MonodromyOrbit → RawOrbit
    finite-to-raw = SQ.rec SQ.squash/ SQ.[_]
      (λ x y → PT.rec (SQ.squash/ _ _) (λ { (g , h) →
        SQ.eq/ {R = CO.OrbitRel b₀ connected P} x y
          (class-to-raw-relation x y g h) }))

    raw-section : (o : RawOrbit) → finite-to-raw (raw-to-finite o) ≡ o
    raw-section = SQ.elimProp (λ _ → SQ.squash/ _ _) (λ _ → refl)
    finite-section : (o : MonodromyOrbit) → raw-to-finite (finite-to-raw o) ≡ o
    finite-section = SQ.elimProp (λ _ → SQ.squash/ _ _) (λ _ → refl)

  raw-equiv-finite-orbits : RawOrbit ≃ MonodromyOrbit
  raw-equiv-finite-orbits = isoToEquiv
    (iso raw-to-finite finite-to-raw finite-section raw-section)

  total-components-equiv-monodromy-orbits : ST.∥ Σ B P ∥₂ ≃ MonodromyOrbit
  total-components-equiv-monodromy-orbits = compEquiv
    (CO.component-orbit-equiv b₀ connected P) raw-equiv-finite-orbits

  total-components-finite : isFinSet ST.∥ Σ B P ∥₂
  total-components-finite = EquivPresIsFinSet
    (invEquiv total-components-equiv-monodromy-orbits)
    (FO.orbits-finite α gf sf)
