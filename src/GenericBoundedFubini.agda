{-# OPTIONS --cubical --safe #-}
module GenericBoundedFubini where

-- The dependent-sum formula for bases and fibers of arbitrary bounded
-- truncation levels.  Both are raised to a common level, where the closed
-- adjacent-level theorem applies; dimension stability shows that raising
-- changes neither the fiber masses nor the component weights.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinSet.Base using (isPropIsFinSet)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import OpaqueRationalSums using (qsum; qsum-ext)
open import GenericFinite
open import GenericRational using (reciprocal-cong)
open import GenericCardinality
open import GenericDimensionStability using (hcardN-raise)
open import GenericFubiniInterface
open import GeneralFubini using (general-dependent-sum-theorem)

private
  variable
    ℓ : Level
    X : Type ℓ

-- Lower bounds on truncation levels.
data _≼_ : ℕ → ℕ → Type where
  ≼-refl : {m : ℕ} → m ≼ m
  ≼-step : {m n : ℕ} → m ≼ n → m ≼ suc n

≼-suc : {m n : ℕ} → m ≼ n → suc m ≼ suc n
≼-suc ≼-refl = ≼-refl
≼-suc (≼-step p) = ≼-step (≼-suc p)

≼-zero : (n : ℕ) → zero ≼ n
≼-zero zero = ≼-refl
≼-zero (suc n) = ≼-step (≼-zero n)

PF-raise* : {m n : ℕ} → m ≼ n → PF m X → PF n X
PF-raise* ≼-refl f = f
PF-raise* (≼-step {n = n} p) f = PF-raise {n = n} (PF-raise* p f)

hcardN-raise* : {m n : ℕ} (p : m ≼ n) (f : PF m X)
  → hcardN n (PF-raise* p f) ≡ hcardN m f
hcardN-raise* ≼-refl f = refl
hcardN-raise* (≼-step {n = n} p) f =
  hcardN-raise {n = n} (PF-raise* p f) ∙ hcardN-raise* p f

-- One raising step leaves every component weight unchanged.
componentWeightN-raise : {n : ℕ} (f : PF (suc n) X) (c : ST.∥ X ∥₂)
  → componentWeightN {n = suc n} (PF-raise {n = suc n} f) c
    ≡ componentWeightN {n = n} f c
componentWeightN-raise {n = n} f =
  ST.elim (λ _ → isProp→isSet (isSetℚ _ _))
    (λ x → reciprocal-cong
      (hcardN-positive (suc n)
        (PF-loop {n = suc n} (PF-raise {n = suc n} f) x) PT.∣ refl ∣₁)
      (hcardN-positive n (PF-loop {n = n} f x) PT.∣ refl ∣₁)
      (hcardN-raise {n = n} (PF-loop {n = n} f x)))

componentWeightN-raise* : {m n : ℕ} (p : m ≼ n) (f : PF (suc m) X)
  (c : ST.∥ X ∥₂)
  → componentWeightN {n = n} (PF-raise* (≼-suc p) f) c
    ≡ componentWeightN {n = m} f c
componentWeightN-raise* ≼-refl f c = refl
componentWeightN-raise* (≼-step {n = n} p) f c =
  componentWeightN-raise {n = n} (PF-raise* (≼-suc p) f) c
  ∙ componentWeightN-raise* p f c

module _ {ℓ : Level} {m k n : ℕ} (pm : m ≼ n) (pk : k ≼ n) {B : Type ℓ}
  (β : PF (suc m) B) (P : B → Type ℓ) (φ : (b : B) → PF k (P b)) where

  boundedFiberMass : ST.∥ B ∥₂ → ℚ
  boundedFiberMass = ST.rec isSetℚ (λ b → hcardN k (φ b))

  -- The right-hand side uses only the original witnesses and levels.
  boundedRHS : ℚ
  boundedRHS = qsum (_ , PF-components {n = suc m} β)
    (λ c → Rat._·_ (boundedFiberMass c) (componentWeightN {n = m} β c))

  private
    β↑ : PF (suc n) B
    β↑ = PF-raise* (≼-suc pm) β

    φ↑ : (b : B) → PF n (P b)
    φ↑ b = PF-raise* pk (φ b)

    summand↑ : ST.∥ B ∥₂ → ℚ
    summand↑ c = Rat._·_ (fiberMass n β↑ P φ↑ c)
      (componentWeightN {n = n} β↑ c)

  bounded-rhs-agrees : fubiniRHS n β↑ P φ↑ ≡ boundedRHS
  bounded-rhs-agrees =
    cong (λ w → qsum (_ , w) summand↑)
      (isPropIsFinSet (PF-components {n = suc n} β↑)
        (PF-components {n = suc m} β))
    ∙ qsum-ext (_ , PF-components {n = suc m} β) summand↑ _
        (ST.elim (λ _ → isProp→isSet (isSetℚ _ _))
          (λ b → cong₂ Rat._·_ (hcardN-raise* pk (φ b))
            (componentWeightN-raise* pm β ST.∣ b ∣₂)))

  bounded-dependent-sum-theorem :
    Σ[ tf ∈ PF (suc n) (Σ B P) ] (hcardN (suc n) tf ≡ boundedRHS)
  bounded-dependent-sum-theorem =
    general-dependent-sum-theorem n β↑ P φ↑ .fst ,
    general-dependent-sum-theorem n β↑ P φ↑ .snd ∙ bounded-rhs-agrees

  bounded-dependent-sum-formula : (tf : PF (suc n) (Σ B P))
    → hcardN (suc n) tf ≡ boundedRHS
  bounded-dependent-sum-formula tf =
    hcardN-independent {n = suc n} tf (bounded-dependent-sum-theorem .fst)
    ∙ bounded-dependent-sum-theorem .snd

-- The case motivated by maps of field spaces: fibers at the same level as
-- the base.  The total is a π-finite (m+1)-type, computed one level up.
same-level-dependent-sum-formula : {ℓ : Level} (m : ℕ) {B : Type ℓ}
  (β : PF (suc m) B) (P : B → Type ℓ) (φ : (b : B) → PF (suc m) (P b))
  (tf : PF (suc (suc m)) (Σ B P))
  → hcardN (suc (suc m)) tf ≡ boundedRHS (≼-step ≼-refl) ≼-refl β P φ
same-level-dependent-sum-formula m β P φ =
  bounded-dependent-sum-formula (≼-step ≼-refl) ≼-refl β P φ
