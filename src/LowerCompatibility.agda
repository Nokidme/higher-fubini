{-# OPTIONS --cubical --safe #-}
module LowerCompatibility where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet; isContr→isFinSet)
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1)
open import Cubical.Data.Rationals.Base using (isSetℚ)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid
open import GroupoidCardinality using (hcard; ℚAdd)
open import FiniteEvaluation using (finiteSum-ext)
open import FiniteDescent using (cardOf-equiv)
import RationalCounting as RC
open import TwoFinite
open import TwoCardinality
open import LoopCardinality using (reciprocal-cong)

module _ {ℓ : Level} {X : Type ℓ} (fin : PiFiniteGroupoid X) where
  private
    module F = PiFiniteGroupoid fin

  set-loops-finite-groupoid : (x : X) → PiFiniteGroupoid (x ≡ x)
  PiFiniteGroupoid.groupoid (set-loops-finite-groupoid x) =
    isSet→isGroupoid (F.groupoid x x)
  PiFiniteGroupoid.finite-components (set-loops-finite-groupoid x) =
    EquivPresIsFinSet (invEquiv (ST.setTruncIdempotent≃ (F.groupoid x x)))
      (F.finite-loops x)
  PiFiniteGroupoid.finite-loops (set-loops-finite-groupoid x) p =
    isContr→isFinSet (refl , F.groupoid x x p p refl)

  groupoid-as-two-finite : PiFinite2 X
  PiFinite2.two-type groupoid-as-two-finite = isGroupoid→is2Groupoid F.groupoid
  PiFinite2.finite-components groupoid-as-two-finite = F.finite-components
  PiFinite2.finite-loop-groupoids groupoid-as-two-finite = set-loops-finite-groupoid

  groupoid-pi1-count : (x : X)
    → loop-component-count groupoid-as-two-finite x ≡ loop-size fin x
  groupoid-pi1-count x = cardOf-equiv
    (ST.setTruncIdempotent≃ (F.groupoid x x))
    (PiFiniteGroupoid.finite-components (set-loops-finite-groupoid x))
    (F.finite-loops x)

  groupoid-pi2-count : (x : X)
    → identity-2-loop-count groupoid-as-two-finite x ≡ 1
  groupoid-pi2-count x = isContr→card≡1
    (_ , PiFiniteGroupoid.finite-loops (set-loops-finite-groupoid x) refl)
    (refl , F.groupoid x x refl refl refl)

  groupoid-point-weight : (x : X)
    → point-weight2 groupoid-as-two-finite x ≡ point-weight fin x
  groupoid-point-weight x = cong
      (λ n → RC.r n (loop-component-count groupoid-as-two-finite x)
        (loop-component-count-positive groupoid-as-two-finite x))
      (groupoid-pi2-count x)
    ∙ reciprocal-cong (loop-component-count-positive groupoid-as-two-finite x)
        (loop-size-positive fin x) (groupoid-pi1-count x)

  groupoid-component-weight : (c : ST.∥ X ∥₂)
    → component-weight2 groupoid-as-two-finite c ≡ component-weight fin c
  groupoid-component-weight = ST.elim
    (λ _ → isProp→isSet (isSetℚ _ _)) groupoid-point-weight

  hcard2-extends-hcard1 : hcard2 groupoid-as-two-finite ≡ hcard fin
  hcard2-extends-hcard1 = finiteSum-ext ℚAdd F.finite-components
    (component-weight2 groupoid-as-two-finite) (component-weight fin)
    groupoid-component-weight
