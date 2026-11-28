{-# OPTIONS --cubical --safe #-}
module GenericLiftMass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import GenericFinite
open import GenericCardinality
open import GenericRational using (qzero; natℚ)
open import GenericMonodromy using (componentAction)
open import GenericLoopGeometry
open import GenericSupportSum using (finite-support-sum; supportFinite)
open import MonodromyAction using (LoopClasses)
open import ActionGroupoid using (act)
import FiniteTransporters as FT
open import OpaqueRationalSums using (qsum)

module _ {ℓ : Level} {B : Type ℓ} {n : ℕ}
  (β : PF (suc (suc n)) B) (P : B → Type ℓ)
  (φ : (c : B) → PF (suc n) (P c)) (b : B) (x : P b) where
  private
    α = componentAction P b
    gf = PF-components {n = suc n} (PF-loop {n = suc n} β b)
    sf = PF-components {n = suc n} (φ b)
    z = ST.∣ x ∣₂
    qfin : (p : b ≡ b) → PF n (inverseLift P b x p)
    qfin = inverseLift-finite P b x {n = n} (φ b)

  liftMass : LoopClasses b → ℚ
  liftMass = ST.rec isSetℚ (λ p → hcardN n (qfin p))

  fiberLoopMass : ℚ
  fiberLoopMass = hcardN n (PF-loop (φ b) x)

  Fixed : LoopClasses b → Type ℓ
  Fixed g = act α g z ≡ z

  fixed-isProp : (g : LoopClasses b) → isProp (Fixed g)
  fixed-isProp g = ST.squash₂ _ _

  fixed-dec : (g : LoopClasses b) → Dec (Fixed g)
  fixed-dec g = isFinSet→Discrete sf (act α g z) z

  private
    mass-when-fixed-point : (p : b ≡ b) → Fixed ST.∣ p ∣₂
      → hcardN n (qfin p) ≡ fiberLoopMass
    mass-when-fixed-point p fixed = PT.rec (isSetℚ _ _)
      (λ q → hcardN-equiv {n = n} (invEquiv (compPathlEquiv q))
        (qfin p) (PF-loop (φ b) x))
      (invEq (inverseLift-mere-fixed P b x p) fixed)

    mass-when-moving-point : (p : b ≡ b) → (Fixed ST.∣ p ∣₂ → ⊥)
      → hcardN n (qfin p) ≡ qzero
    mass-when-moving-point p moving = hcardN-uninhabited {n = n} (qfin p)
      (λ q → moving (equivFun (inverseLift-mere-fixed P b x p) PT.∣ q ∣₁))

  mass-when-fixed : (g : LoopClasses b) → Fixed g → liftMass g ≡ fiberLoopMass
  mass-when-fixed = ST.elim
    (λ _ → isProp→isSet (isPropΠ λ _ → isSetℚ _ _)) mass-when-fixed-point

  mass-when-moving : (g : LoopClasses b) → (Fixed g → ⊥) → liftMass g ≡ qzero
  mass-when-moving = ST.elim
    (λ _ → isProp→isSet (isPropΠ λ _ → isSetℚ _ _)) mass-when-moving-point

  stabilizer-mass-sum : qsum (_ , gf) liftMass
    ≡ Rat._·_ (natℚ (FT.stabilizer-count α gf sf z)) fiberLoopMass
  stabilizer-mass-sum = finite-support-sum (_ , gf) Fixed fixed-isProp fixed-dec
    liftMass fiberLoopMass mass-when-fixed mass-when-moving
    ∙ cong (λ k → Rat._·_ (natℚ k) fiberLoopMass)
      (cong fst (isPropIsFinSet
        (supportFinite (_ , gf) Fixed fixed-isProp fixed-dec)
        (FT.stabilizer-finite α gf sf z)))
