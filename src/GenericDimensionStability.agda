{-# OPTIONS --cubical --safe #-}
module GenericDimensionStability where

-- These are derived laws of the actual recursively defined cardinality.
-- No stability or normalization law is a field of PF.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinSet.Base using (isFinSet; isFinSet→isSet)
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1; cardEquiv)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import GenericFinite
open import GenericRational
open import GenericCardinality
open import GenericSupportSum using (constant-sum-product)
open import OpaqueRationalSums using (qsum-ext)

private
  variable
    ℓ : Level
    X : Type ℓ

hcardN-contractible : (n : ℕ) (f : PF n X) → isContr X
  → hcardN n f ≡ qone
hcardN-contractible zero f c = cong natℚ (isContr→card≡1 (_ , f) c)
hcardN-contractible (suc n) f c =
  hcardN-connected {n = n} f (fst c) (ST.isContr→isContrSetTrunc c)
  ∙ inverse-unique (hcardN n (PF-loop {n = n} f (fst c)))
      (pointWeightN {n = n} f (fst c)) qone
      (pointWeightN-unit {n = n} f (fst c))
      (Rat.·IdR _ ∙ hcardN-contractible n (PF-loop {n = n} f (fst c))
        (isContr→isContrPath c (fst c) (fst c)))

pointWeightN-finite-set : {n : ℕ} (f : PF (suc n) X)
  → isFinSet X → (x : X) → pointWeightN {n = n} f x ≡ qone
pointWeightN-finite-set {n = n} f finite x =
  inverse-unique (hcardN n (PF-loop {n = n} f x))
    (pointWeightN {n = n} f x) qone (pointWeightN-unit {n = n} f x)
    (Rat.·IdR _ ∙ hcardN-contractible n (PF-loop {n = n} f x)
      (refl , isFinSet→isSet finite x x refl))

componentWeightN-finite-set : {n : ℕ} (f : PF (suc n) X)
  → isFinSet X → (c : ST.∥ X ∥₂) → componentWeightN {n = n} f c ≡ qone
componentWeightN-finite-set {n = n} f finite =
  ST.elim (λ _ → isProp→isSet (isSetℚ _ _))
    (pointWeightN-finite-set {n = n} f finite)

hcardN-finite-set : (n : ℕ) (f : PF n X) (finite : isFinSet X)
  → hcardN n f ≡ natℚ (fst finite)
hcardN-finite-set zero f finite =
  hcardN-independent {n = zero} f finite
hcardN-finite-set (suc n) f finite =
  qsum-ext (_ , PF-components {n = suc n} f)
    (componentWeightN {n = n} f) (λ _ → qone)
    (componentWeightN-finite-set {n = n} f finite)
  ∙ constant-sum-product (_ , PF-components {n = suc n} f) qone
  ∙ Rat.·IdR _
  ∙ cong natℚ (cardEquiv (_ , PF-components {n = suc n} f) (_ , finite)
      PT.∣ ST.setTruncIdempotent≃ (isFinSet→isSet finite) ∣₁)

-- Raising does not change components; its loop witnesses are recursively
-- raised.  The successor proof therefore compares certified reciprocals
-- using exactly the lower-dimensional induction hypothesis.
hcardN-raise : {n : ℕ} (f : PF n X)
  → hcardN (suc n) (PF-raise {n = n} f) ≡ hcardN n f
hcardN-raise {n = zero} f = hcardN-finite-set 1 (PF-raise {n = zero} f) f
hcardN-raise {n = suc n} f =
  qsum-ext (_ , PF-components {n = suc n} f)
    (componentWeightN {n = suc n} (PF-raise {n = suc n} f))
    (componentWeightN {n = n} f)
    (ST.elim (λ _ → isProp→isSet (isSetℚ _ _))
      (λ x → reciprocal-cong
        (hcardN-positive (suc n)
          (PF-loop {n = suc n} (PF-raise {n = suc n} f) x) PT.∣ refl ∣₁)
        (hcardN-positive n (PF-loop {n = n} f x) PT.∣ refl ∣₁)
        (hcardN-raise {n = n} (PF-loop {n = n} f x))))
