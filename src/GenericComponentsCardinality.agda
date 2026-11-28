{-# OPTIONS --cubical --safe #-}
module GenericComponentsCardinality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import GenericFinite
open import GenericRational using (reciprocal-cong)
open import GenericCardinality
open import GenericGeometryComponents

-- Comparing actual loop spaces suffices at every dimension.  The equality
-- of lower cardinalities is proved by equivalence invariance; positivity
-- witnesses are compared only by the certified reciprocal congruence law.
pointWeightN-loop-equiv : {ℓ : Level} (n : ℕ) {X Y : Type ℓ}
  (f : PF (suc n) X) (g : PF (suc n) Y) (x : X) (y : Y)
  → (x ≡ x) ≃ (y ≡ y)
  → pointWeightN {n = n} f x ≡ pointWeightN {n = n} g y
pointWeightN-loop-equiv n f g x y e = reciprocal-cong
  (hcardN-positive n (PF-loop {n = n} f x) PT.∣ refl ∣₁)
  (hcardN-positive n (PF-loop {n = n} g y) PT.∣ refl ∣₁)
  (hcardN-equiv {n = n} e (PF-loop {n = n} f x) (PF-loop {n = n} g y))

component-pointWeightN : {ℓ : Level} (n : ℕ) {X : Type ℓ}
  (f : PF (suc n) X) (c : ST.∥ X ∥₂) (u : component X c)
  → pointWeightN {n = n} (PF-component (suc n) f c) u
    ≡ pointWeightN {n = n} f (fst u)
component-pointWeightN n {X = X} f c u = pointWeightN-loop-equiv n
  (PF-component (suc n) f c) f u (fst u) (component-loop-equiv X c u)

-- Mere inhabitation is eliminated only into an equality of rationals.
-- There is no chosen representative of a component in this theorem.
component-hcardN : {ℓ : Level} (n : ℕ) {X : Type ℓ}
  (f : PF (suc n) X) (c : ST.∥ X ∥₂)
  → hcardN (suc n) (PF-component (suc n) f c)
    ≡ componentWeightN {n = n} f c
component-hcardN n {X = X} f c = PT.rec (isSetℚ _ _)
  (λ u → hcardN-connected {n = n} (PF-component (suc n) f c) u
      (component-connected X c)
    ∙ component-pointWeightN n f c u
    ∙ sym (componentWeightN-β {n = n} f (fst u))
    ∙ cong (componentWeightN {n = n} f) (snd u))
  (component-merely-inhabited X c)
