{-# OPTIONS --cubical --safe #-}
module MonodromyAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using
  (assoc; rUnit; lUnit; rCancel; lCancel; symDistr)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Algebra.Group.Base using (Group; makeGroup)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.Rationals.Base using (isSetℚ)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid; component-weight)
open import TwoFinite using (PiFinite2)
open import ActionGroupoid using (Action; act; act-id; act-comp)
import FiniteOrbits as FO
open import ComponentMonodromy using (monodromy; transport-preserves-weight)

-- Small fundamental-group construction on precisely the same set-truncated
-- loop carrier as ComponentMonodromy. No choice or hcard formula is assumed.
module _ {ℓ : Level} {B : Type ℓ} (b : B) where
  LoopClasses : Type ℓ
  LoopClasses = ST.∥ b ≡ b ∥₂

  loop-product : LoopClasses → LoopClasses → LoopClasses
  loop-product = ST.rec2 ST.isSetSetTrunc (λ p q → ST.∣ p ∙ q ∣₂)

  loop-inverse : LoopClasses → LoopClasses
  loop-inverse = ST.map sym

  fundamental-group : Group ℓ
  fundamental-group = makeGroup ST.∣ refl ∣₂ loop-product loop-inverse
    ST.isSetSetTrunc
    (ST.elim3 (λ _ _ _ → isProp→isSet (ST.isSetSetTrunc _ _))
      (λ p q r → cong ST.∣_∣₂ (assoc p q r)))
    (ST.elim (λ _ → isProp→isSet (ST.isSetSetTrunc _ _))
      (λ p → cong ST.∣_∣₂ (sym (rUnit p))))
    (ST.elim (λ _ → isProp→isSet (ST.isSetSetTrunc _ _))
      (λ p → cong ST.∣_∣₂ (sym (lUnit p))))
    (ST.elim (λ _ → isProp→isSet (ST.isSetSetTrunc _ _))
      (λ p → cong ST.∣_∣₂ (rCancel p)))
    (ST.elim (λ _ → isProp→isSet (ST.isSetSetTrunc _ _))
      (λ p → cong ST.∣_∣₂ (lCancel p)))

module _ {ℓ : Level} {B : Type ℓ} (P : B → Type ℓ)
  (fiber-finite : (b : B) → PiFiniteGroupoid (P b)) (b : B) where

  FiberComponents : Type ℓ
  FiberComponents = ST.∥ P b ∥₂

  -- Right transport is converted to the left Action API by inversion.
  component-action : Action (fundamental-group b) FiberComponents
  act component-action g = monodromy P fiber-finite b (loop-inverse b g)
  act-id component-action s = substRefl {B = λ y → ST.∥ P y ∥₂} s
  act-comp component-action = ST.elim2
    (λ _ _ → isSetΠ (λ _ → isProp→isSet (ST.isSetSetTrunc _ _)))
    (λ p q s → cong (λ r → subst (λ y → ST.∥ P y ∥₂) r s) (symDistr p q)
      ∙ substComposite (λ y → ST.∥ P y ∥₂) (sym q) (sym p) s)

  component-action-preserves-weight : (g : LoopClasses b) (s : FiberComponents)
    → component-weight (fiber-finite b) (act component-action g s)
      ≡ component-weight (fiber-finite b) s
  component-action-preserves-weight = ST.elim
    (λ _ → isSetΠ (λ _ → isProp→isSet (isSetℚ _ _)))
    (λ p s → transport-preserves-weight P fiber-finite (sym p) s)

  module _ (base-finite : PiFinite2 B) where
    fundamental-group-finite : isFinSet (LoopClasses b)
    fundamental-group-finite = PiFiniteGroupoid.finite-components
      (PiFinite2.finite-loop-groupoids base-finite b)

    monodromy-orbits-finite : isFinSet
      (FO.OrbitSet component-action fundamental-group-finite
        (PiFiniteGroupoid.finite-components (fiber-finite b)))
    monodromy-orbits-finite = FO.orbits-finite component-action
      fundamental-group-finite (PiFiniteGroupoid.finite-components (fiber-finite b))
