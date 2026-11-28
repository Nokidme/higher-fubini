{-# OPTIONS --cubical --safe #-}
module GenericSupportSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
import Cubical.Data.Empty
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
open import Cubical.Data.FinSet.Properties using (isDecProp→isFinSet)
open import Cubical.Data.Nat.Order using (_>_; suc-≤-suc; zero-≤)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import OpaqueRationalSums
open import WeightedFiniteFubini using (finite-fubini)
open import WeightedSumLaws using (qsum-constant; ratio-scale)
open import GenericRational using (natℚ; qzero)

private
  onePositive : 1 > 0
  onePositive = suc-≤-suc zero-≤

constant-sum-product : {ℓ : Level} (A : FinSet ℓ) (k : ℚ)
  → qsum A (λ _ → k) ≡ Rat._·_ (natℚ (fst (snd A))) k
constant-sum-product A k = qsum-constant A k
  ∙ sym (Rat.·IdL _)
  ∙ sym (ratio-scale (fst (snd A)) 1 onePositive k)

module _ {ℓ : Level} (A : FinSet ℓ) (R : fst A → Type ℓ)
  (rp : (a : fst A) → isProp (R a))
  (rd : (a : fst A) → Dec (R a)) where
  supportFinite : isFinSet (Σ (fst A) R)
  supportFinite = isFinSetΣ A (λ a → R a , isDecProp→isFinSet (rp a) (rd a))

  private
    rf : (a : fst A) → isFinSet (R a)
    rf a = isDecProp→isFinSet (rp a) (rd a)

    support-fiber-sum : (a : fst A) (u : ℚ) (k : ℚ)
      → (rfin : isFinSet (R a))
      → (R a → u ≡ k) → ((R a → Cubical.Data.Empty.⊥) → u ≡ qzero)
      → u ≡ qsum (R a , rfin) (λ _ → k)
    support-fiber-sum a u k rfin inside outside with rd a
    ... | yes r = inside r ∙ sym (qsum-singleton (R a , rfin)
      (r , rp a r) (λ _ → k))
    ... | no absent = outside absent ∙ sym (qsum-empty (R a , rfin) absent (λ _ → k))

  finite-support-sum : (u : fst A → ℚ) (k : ℚ)
    → ((a : fst A) → R a → u a ≡ k)
    → ((a : fst A) → (R a → Cubical.Data.Empty.⊥) → u a ≡ qzero)
    → qsum A u ≡ Rat._·_ (natℚ (fst supportFinite)) k
  finite-support-sum u k inside outside =
    qsum-ext A u (λ a → qsum (R a , rf a) (λ _ → k))
      (λ a → support-fiber-sum a (u a) k (rf a) (inside a) (outside a))
    ∙ sym (finite-fubini A (λ a → R a , rf a) (λ _ → k))
    ∙ constant-sum-product (_ , supportFinite) k
