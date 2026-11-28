{-# OPTIONS --cubical --safe #-}
module GenericMonodromy where

-- The action and orbit classification use no truncation bound on B or P.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (symDistr)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import ActionGroupoid using (Action; act; act-id; act-comp)
open import MonodromyAction using (fundamental-group; LoopClasses; loop-inverse)
import ComponentOrbits as CO
import FiniteOrbits as FO

module _ {ℓ : Level} {B : Type ℓ} (P : B → Type ℓ) (b : B) where
  componentAction : Action (fundamental-group b) ST.∥ P b ∥₂
  act componentAction = ST.rec (isSetΠ (λ _ → ST.isSetSetTrunc))
    (λ p s → subst (λ y → ST.∥ P y ∥₂) (sym p) s)
  act-id componentAction s = substRefl {B = λ y → ST.∥ P y ∥₂} s
  act-comp componentAction = ST.elim2
    (λ _ _ → isSetΠ (λ _ → isProp→isSet (ST.isSetSetTrunc _ _)))
    (λ p q s → cong (λ r → subst (λ y → ST.∥ P y ∥₂) r s) (symDistr p q)
      ∙ substComposite (λ y → ST.∥ P y ∥₂) (sym q) (sym p) s)

module _ {ℓ : Level} {B : Type ℓ} (b : B)
  (connected : isContr ST.∥ B ∥₂) (P : B → Type ℓ)
  (gf : isFinSet (LoopClasses b)) (sf : isFinSet ST.∥ P b ∥₂) where
  private
    α = componentAction P b
    Raw = CO.Orbit b connected P

  FiniteOrbit : Type ℓ
  FiniteOrbit = FO.OrbitSet α gf sf

  private
    raw-to-finite : Raw → FiniteOrbit
    raw-to-finite = SQ.rec SQ.squash/ SQ.[_]
      (λ x y → PT.rec (SQ.squash/ _ _)
        (λ { (p , h) → SQ.eq/ x y PT.∣ ST.∣ sym p ∣₂ , h ∣₁ }))

    class-to-raw : (x y : ST.∥ P b ∥₂) (g : LoopClasses b)
      → act α g x ≡ y → CO.OrbitRel b connected P x y
    class-to-raw x y = ST.elim
      (λ _ → isSetΠ (λ _ → isProp→isSet PT.isPropPropTrunc))
      (λ p h → PT.∣ sym p , h ∣₁)

    finite-to-raw : FiniteOrbit → Raw
    finite-to-raw = SQ.rec SQ.squash/ SQ.[_]
      (λ x y → PT.rec (SQ.squash/ _ _)
        (λ { (g , h) → SQ.eq/ {R = CO.OrbitRel b connected P} x y
          (class-to-raw x y g h) }))

    raw-section : (o : Raw) → finite-to-raw (raw-to-finite o) ≡ o
    raw-section = SQ.elimProp (λ _ → SQ.squash/ _ _) (λ _ → refl)
    finite-section : (o : FiniteOrbit) → raw-to-finite (finite-to-raw o) ≡ o
    finite-section = SQ.elimProp (λ _ → SQ.squash/ _ _) (λ _ → refl)

  raw-finite-equiv : Raw ≃ FiniteOrbit
  raw-finite-equiv = isoToEquiv
    (iso raw-to-finite finite-to-raw finite-section raw-section)

  total-orbit-equiv : ST.∥ Σ B P ∥₂ ≃ FiniteOrbit
  total-orbit-equiv = compEquiv (CO.component-orbit-equiv b connected P) raw-finite-equiv

  total-components-finite : isFinSet ST.∥ Σ B P ∥₂
  total-components-finite = EquivPresIsFinSet (invEquiv total-orbit-equiv)
    (FO.orbits-finite α gf sf)

  total-orbit-base : (x : P b)
    → equivFun total-orbit-equiv ST.∣ b , x ∣₂ ≡ SQ.[ ST.∣ x ∣₂ ]
  total-orbit-base x = cong raw-to-finite (CO.base-orbit-path b connected P x)
