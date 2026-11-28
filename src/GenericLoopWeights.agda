{-# OPTIONS --cubical --safe #-}
module GenericLoopWeights where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
open import GenericFinite
open import GenericCardinality
open import GenericRational using (inverse-unique; natℚ)
open import GenericSupportSum using (constant-sum-product)
open import OpaqueRationalSums using (qsum; qsum-ext)
open import LoopCardinality using (double-loop-translation)
open import GenericMonodromy using (componentAction)
open import ActionGroupoid using (act)
open import MonodromyAction using (LoopClasses)

-- Comparing the loop types suffices; the ambient types need not be equivalent.
pointWeightN-loop-equiv : {ℓ : Level} {X Y : Type ℓ} {n : ℕ}
  (f : PF (suc n) X) (g : PF (suc n) Y) (x : X) (y : Y)
  → (x ≡ x) ≃ (y ≡ y) → pointWeightN f x ≡ pointWeightN g y
pointWeightN-loop-equiv {n = n} f g x y e = inverse-unique
  (hcardN n (PF-loop g y)) (pointWeightN f x) (pointWeightN g y)
  (cong (λ q → Rat._·_ q (pointWeightN f x))
    (sym (hcardN-equiv {n = n} e (PF-loop f x) (PF-loop g y)))
   ∙ pointWeightN-unit f x)
  (pointWeightN-unit g y)

module _ {ℓ : Level} {B : Type ℓ} {n : ℕ}
  (β : PF (suc (suc n)) B) (b : B) where
  private
    lf : PF (suc n) (b ≡ b)
    lf = PF-loop {n = suc n} β b

  loopComponentWeight : ℚ
  loopComponentWeight = pointWeightN lf refl

  doubleLoopMass : ℚ
  doubleLoopMass = hcardN n (PF-loop lf refl)

  loop-point-weight-uniform : (p : b ≡ b)
    → pointWeightN lf p ≡ loopComponentWeight
  loop-point-weight-uniform p = pointWeightN-loop-equiv lf lf p refl
    (invEquiv (double-loop-translation p))

  loop-component-weight-uniform : (g : ST.∥ b ≡ b ∥₂)
    → componentWeightN lf g ≡ loopComponentWeight
  loop-component-weight-uniform = ST.elim
    (λ _ → isProp→isSet (isSetℚ _ _)) loop-point-weight-uniform

  loop-cardinality-uniform : hcardN (suc n) lf
    ≡ Rat._·_ (natℚ (fst (PF-components {n = suc n} lf))) loopComponentWeight
  loop-cardinality-uniform = qsum-ext (_ , PF-components {n = suc n} lf)
    (componentWeightN lf) (λ _ → loopComponentWeight) loop-component-weight-uniform
    ∙ constant-sum-product (_ , PF-components {n = suc n} lf) loopComponentWeight

  loop-double-unit : Rat._·_ loopComponentWeight doubleLoopMass
    ≡ GenericRational.qone
  loop-double-unit = Rat.·Comm loopComponentWeight doubleLoopMass
    ∙ pointWeightN-unit lf refl

module _ {ℓ : Level} {B : Type ℓ} {n : ℕ} (P : B → Type ℓ)
  (φ : (b : B) → PF (suc n) (P b)) where

  transport-preserves-recursive-weight : {b c : B} (p : b ≡ c)
    (s : ST.∥ P b ∥₂)
    → componentWeightN (φ c) (subst (λ y → ST.∥ P y ∥₂) p s)
      ≡ componentWeightN (φ b) s
  transport-preserves-recursive-weight {b = b} =
    J (λ c p → (s : ST.∥ P b ∥₂)
      → componentWeightN (φ c) (subst (λ y → ST.∥ P y ∥₂) p s)
        ≡ componentWeightN (φ b) s)
      (λ s → cong (componentWeightN (φ b))
        (substRefl {B = λ y → ST.∥ P y ∥₂} s))

  monodromy-preserves-recursive-weight : (b : B)
    (g : LoopClasses b) (s : ST.∥ P b ∥₂)
    → componentWeightN (φ b) (act (componentAction P b) g s)
      ≡ componentWeightN (φ b) s
  monodromy-preserves-recursive-weight b = ST.elim
    (λ _ → isSetΠ (λ _ → isProp→isSet (isSetℚ _ _)))
    (λ p s → transport-preserves-recursive-weight (sym p) s)
