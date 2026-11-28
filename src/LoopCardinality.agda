{-# OPTIONS --cubical --safe #-}
module LoopCardinality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_; isProp≤)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.HITs.SetTruncation as ST
open import FiniteDescent using (cardOf-equiv)
open import FiniteGroupoid
open import GroupoidCardinality using (hcard; sumFinite; ℚAdd)
open import FiniteEvaluation using (finiteSum-ext; finiteSum-const)
import RationalCounting as RC

-- Translation in an actual loop space identifies all of its automorphism
-- spaces. No connectedness of the loop space itself is assumed.
double-loop-translation : {ℓ : Level} {X : Type ℓ} {x : X} (p : x ≡ x)
  → (refl {x = x} ≡ refl) ≃ (p ≡ p)
double-loop-translation p = compEquiv
  (congEquiv {x = refl} {y = refl} (compPathlEquiv p))
  (pathToEquiv (λ i → rUnit p (~ i) ≡ rUnit p (~ i)))

reciprocal-cong : {m n : ℕ} (mp : m > 0) (np : n > 0)
  → m ≡ n → RC.r 1 m mp ≡ RC.r 1 n np
reciprocal-cong mp np q = cong (λ z → RC.r 1 (fst z) (snd z))
  (Σ≡Prop (λ _ → isProp≤) q)

module _ {ℓ : Level} {X : Type ℓ} (x : X)
  (fin : PiFiniteGroupoid (x ≡ x)) where
  private
    module F = PiFiniteGroupoid fin

  pi1-size : ℕ
  pi1-size = fst F.finite-components

  pi2-size : ℕ
  pi2-size = loop-size fin refl

  pi2-positive : pi2-size > 0
  pi2-positive = loop-size-positive fin refl

  double-loop-count-uniform : (p : x ≡ x) → loop-size fin p ≡ pi2-size
  double-loop-count-uniform p = sym (cardOf-equiv (double-loop-translation p)
    (F.finite-loops refl) (F.finite-loops p))

  loop-weight-uniform : (p : x ≡ x)
    → point-weight fin p ≡ RC.r 1 pi2-size pi2-positive
  loop-weight-uniform p = reciprocal-cong (loop-size-positive fin p)
    pi2-positive (double-loop-count-uniform p)

  component-weight-uniform : (c : ST.∥ x ≡ x ∥₂)
    → component-weight fin c ≡ RC.r 1 pi2-size pi2-positive
  component-weight-uniform = ST.elim (λ c → isProp→isSet (isSetℚ _ _))
    loop-weight-uniform

  -- This is the original 1-type invariant applied to ΩX, not a new definition.
  loop-hcard-ratio : hcard fin ≡ RC.r pi1-size pi2-size pi2-positive
  loop-hcard-ratio = finiteSum-ext ℚAdd F.finite-components
      (component-weight fin) (λ _ → RC.r 1 pi2-size pi2-positive)
      component-weight-uniform
    ∙ finiteSum-const ℚAdd F.finite-components (RC.r 1 pi2-size pi2-positive)
    ∙ RC.repeat-reciprocal pi1-size pi2-size pi2-positive
