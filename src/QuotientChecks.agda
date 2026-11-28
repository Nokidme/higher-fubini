{-# OPTIONS --cubical --safe #-}
module QuotientChecks where

-- These counts use proved equivalences, not an assumed mass formula.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isFinSetUnit; isContr→isFinSet)
open import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import ActionGroupoid using (Action; act; act-id; act-comp; Stabilizer)
open import FreeAction using (C₂; regular; Q; free-C₂-contractible)
open import FiniteDescent using (cardOf-equiv; cardOf-coherent)
import FiniteTransporters as FT
import FiniteOrbits as FO

trivial₂ : Action C₂ Bool
act trivial₂ g x = x
act-id trivial₂ x = refl
act-comp trivial₂ g h x = refl

trivial-stabilizer-iso : Iso (Stabilizer trivial₂ false) Bool
Iso.fun trivial-stabilizer-iso = fst
Iso.inv trivial-stabilizer-iso g = g , refl
Iso.rightInv trivial-stabilizer-iso g = refl
Iso.leftInv trivial-stabilizer-iso (g , p) = Σ≡Prop (λ h → isSetBool _ _) refl

free-stabilizer-iso : Iso (Stabilizer (regular C₂) false) Unit
Iso.fun free-stabilizer-iso t = tt
Iso.inv free-stabilizer-iso tt = false , refl
Iso.rightInv free-stabilizer-iso tt = refl
Iso.leftInv free-stabilizer-iso (g , p) =
  Σ≡Prop (λ h → isSetBool _ _) (sym (sym (⊕-identityʳ g) ∙ p))

trivial-stabilizer-two : FT.stabilizer-count trivial₂ isFinSetBool isFinSetBool false ≡ 2
trivial-stabilizer-two = cardOf-equiv (isoToEquiv trivial-stabilizer-iso)
  (FT.stabilizer-finite trivial₂ isFinSetBool isFinSetBool false) isFinSetBool
free-stabilizer-one : FT.stabilizer-count (regular C₂) isFinSetBool isFinSetBool false ≡ 1
free-stabilizer-one = cardOf-equiv (isoToEquiv free-stabilizer-iso)
  (FT.stabilizer-finite (regular C₂) isFinSetBool isFinSetBool false) isFinSetUnit

TrivialOrbits : Type₀
TrivialOrbits = FO.OrbitSet trivial₂ isFinSetBool isFinSetBool
trivial-orbit-value : TrivialOrbits → Bool
trivial-orbit-value = SQ.rec isSetBool (λ x → x)
  (λ x y → PT.rec (isSetBool x y) snd)
trivial-orbits-iso : Iso TrivialOrbits Bool
Iso.fun trivial-orbits-iso = trivial-orbit-value
Iso.inv trivial-orbits-iso = SQ.[_]
Iso.rightInv trivial-orbits-iso x = refl
Iso.leftInv trivial-orbits-iso = SQ.elimProp (λ x → SQ.squash/ _ _) (λ x → refl)

trivial-components-two : fst (FO.orbits-finite trivial₂ isFinSetBool isFinSetBool) ≡ 2
trivial-components-two = cardOf-equiv (isoToEquiv trivial-orbits-iso)
  (FO.orbits-finite trivial₂ isFinSetBool isFinSetBool) isFinSetBool

regular-components-contractible : isContr ST.∥ Q C₂ ∥₂
regular-components-contractible = ST.∣_∣₂ (fst free-C₂-contractible) ,
  ST.elim (λ q → isProp→isSet (ST.squash₂ _ _))
    (λ q → cong ST.∣_∣₂ (snd free-C₂-contractible q))
free-components-one : fst (FO.components-finite (regular C₂) isFinSetBool isFinSetBool) ≡ 1
free-components-one = cardOf-coherent
  (FO.components-finite (regular C₂) isFinSetBool isFinSetBool)
  (isContr→isFinSet regular-components-contractible)

-- Separate component/stabilizer counts only; the mass theorem is not asserted.
