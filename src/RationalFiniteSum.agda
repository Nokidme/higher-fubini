{-# OPTIONS --cubical --safe #-}
module RationalFiniteSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Nat as Nat
open import Cubical.Data.Nat.Order using (_>_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt*; isContrUnit*)
open import Cubical.Data.Empty as Empty using (rec*)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ; [_/_])
open import Cubical.Data.Rationals.Properties using (_+_)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
import Cubical.Data.FinSet.Induction as Ind
import Cubical.Data.FinSet.Cardinality as NC
import RationalCounting as RC
open import GroupoidCardinality using (sumFinite)
open import OpaqueRationalSums using
  (qsum; qsum-β; qsum-empty; qsum-singleton; qsum-coproduct; qsum-ext)

-- The induction uses qsum exclusively.  The qsum-β representation theorem is
-- used only once, after induction has established the result for arbitrary X.
module _ {ℓ : Level} (d : ℕ) (dp : d > 0) where
  abstract
    fraction : ℕ → ℚ
    fraction n = RC.r n d dp

    fraction-β : (n : ℕ) → fraction n ≡ RC.r n d dp
    fraction-β n = refl

    fraction-zero : fraction 0 ≡ [ pos 0 / (1+ 0) ]
    fraction-zero = RC.r-zero d dp

    fraction-add : (m n : ℕ) → fraction m + fraction n ≡ fraction (m Nat.+ n)
    fraction-add m n = RC.r-add m n d dp

  private
    U : FinSet ℓ
    U = Ind.𝟙 {ℓ = ℓ}

    Z : FinSet ℓ
    Z = Ind.𝟘 {ℓ = ℓ}

    P : FinSet ℓ → Type ℓ
    P X = (f : fst X → ℕ)
      → qsum X (λ x → fraction (f x)) ≡ fraction (NC.sum X f)

  base : P Z
  base f = qsum-empty Z Empty.rec* (λ x → fraction (f x))
    ∙ sym fraction-zero
    ∙ cong fraction (sym (NC.sum𝟘 {ℓ = ℓ} f))

  singleton : (f : fst U → ℕ)
    → qsum U (λ x → fraction (f x)) ≡ fraction (f tt*)
  singleton f = qsum-singleton U isContrUnit* (λ x → fraction (f x))

  natural-split : (X : FinSet ℓ) (f : fst (Ind._+_ U X) → ℕ)
    → NC.sum (Ind._+_ U X) f ≡ f (inl tt*) Nat.+ NC.sum X (λ x → f (inr x))
  natural-split X f = NC.sum⊎ U X f
    ∙ cong (Nat._+ NC.sum X (λ x → f (inr x)))
        (NC.sum𝟙 {ℓ = ℓ} (λ x → f (inl x)))

  step : {X : FinSet ℓ} → P X → P (Ind._+_ U X)
  step {X} ih f = qsum-coproduct U X (λ x → fraction (f x))
    ∙ cong₂ _+_ (singleton (λ x → f (inl x))) (ih (λ x → f (inr x)))
    ∙ fraction-add (f (inl tt*)) (NC.sum X (λ x → f (inr x)))
    ∙ cong fraction (sym (natural-split X f))

  opaque-finite-sum : (X : FinSet ℓ) → P X
  opaque-finite-sum = Ind.elimProp𝟙+ P
    (λ X → isPropΠ (λ f → isSetℚ _ _)) base step

  rationalize-finite-sum : (X : FinSet ℓ) (f : fst X → ℕ)
    → sumFinite (snd X) (λ x → RC.r (f x) d dp)
      ≡ RC.r (NC.sum X f) d dp
  rationalize-finite-sum X f =
    sym (qsum-β X (λ x → RC.r (f x) d dp))
    ∙ qsum-ext X (λ x → RC.r (f x) d dp) (λ x → fraction (f x))
        (λ x → sym (fraction-β (f x)))
    ∙ opaque-finite-sum X f
    ∙ fraction-β (NC.sum X f)
