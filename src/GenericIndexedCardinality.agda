{-# OPTIONS --cubical --safe #-}
module GenericIndexedCardinality where

-- Independent finite-set-indexed additivity at successor stages.  No
-- connected-base or general Fubini theorem occurs among the assumptions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.FinSet.Base using (FinSet; isFinSet; isFinSet→isSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.HITs.SetTruncation as ST
open import OpaqueRationalSums using (qsum; qsum-ext)
open import WeightedFiniteFubini using (qsum-equiv; finite-fubini)
open import GenericFinite
open import GenericCardinality
open import GenericGeometryIndexed
open import GenericComponentsCardinality using (pointWeightN-loop-equiv)

module _ {ℓ : Level} (n : ℕ) {A : Type ℓ}
  (finite : isFinSet A) (X : A → Type ℓ)
  (fibers : (a : A) → PF (suc n) (X a))
  (total : PF (suc n) (Σ A X)) where

  indexed-pointWeightN : (a : A) (x : X a)
    → pointWeightN {n = n} total (a , x)
      ≡ pointWeightN {n = n} (fibers a) x
  indexed-pointWeightN a x = pointWeightN-loop-equiv n
    total (fibers a) (a , x) x
    (invEquiv (indexed-loop-equiv (isFinSet→isSet finite) X a x))

  indexed-componentWeightN : (a : A) (c : ST.∥ X a ∥₂)
    → componentWeightN {n = n} total
        (invEq (indexed-components-equiv (isFinSet→isSet finite) X) (a , c))
      ≡ componentWeightN {n = n} (fibers a) c
  indexed-componentWeightN a = ST.elim
    (λ c → isProp→isSet (isSetℚ _ _))
    (λ x → indexed-pointWeightN a x)

indexed-hcardN : {ℓ : Level} (n : ℕ) {A : Type ℓ}
  (finite : isFinSet A) (X : A → Type ℓ)
  (fibers : (a : A) → PF (suc n) (X a))
  → hcardN (suc n) (PF-indexed (suc n) finite X fibers)
    ≡ qsum (A , finite) (λ a → hcardN (suc n) (fibers a))
indexed-hcardN {ℓ = ℓ} n {A = A} finite X fibers =
  qsum-equiv (invEquiv (indexed-components-equiv (isFinSet→isSet finite) X))
    (snd split-components) (PF-components {n = suc n} total)
    (componentWeightN {n = n} total)
  ∙ qsum-ext split-components pulled-weight fiber-weight
      (λ { (a , c) → indexed-componentWeightN n finite X fibers total a c })
  ∙ finite-fubini (A , finite) fiber-components fiber-weight
  where
  total : PF (suc n) (Σ A X)
  total = PF-indexed (suc n) finite X fibers

  fiber-components : A → FinSet ℓ
  fiber-components a = ST.∥ X a ∥₂ , PF-components {n = suc n} (fibers a)

  split-components : FinSet ℓ
  split-components = (Σ[ a ∈ A ] ST.∥ X a ∥₂) ,
    isFinSetΣ (A , finite) fiber-components

  pulled-weight : fst split-components → ℚ
  pulled-weight = componentWeightN {n = n} total
    ∘ invEq (indexed-components-equiv (isFinSet→isSet finite) X)

  fiber-weight : fst split-components → ℚ
  fiber-weight (a , c) = componentWeightN {n = n} (fibers a) c

-- A supplied total witness is handled only by proof independence.
indexed-hcardN-for : {ℓ : Level} (n : ℕ) {A : Type ℓ}
  (finite : isFinSet A) (X : A → Type ℓ)
  (fibers : (a : A) → PF (suc n) (X a))
  (total : PF (suc n) (Σ A X))
  → hcardN (suc n) total
    ≡ qsum (A , finite) (λ a → hcardN (suc n) (fibers a))
indexed-hcardN-for n finite X fibers total =
  hcardN-independent {n = suc n} total (PF-indexed (suc n) finite X fibers)
  ∙ indexed-hcardN n finite X fibers
