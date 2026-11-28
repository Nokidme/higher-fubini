{-# OPTIONS --cubical --safe #-}
module GenericPositiveSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.FinSet.Base
open import Cubical.Data.Rationals.Base using (ℚ)
open import Cubical.Data.Unit using (tt*; isContrUnit*)
open import Cubical.Data.Sum using (inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Data.FinSet.Induction as Ind
open import OpaqueRationalSums
open import GenericRational

qsum-nonnegative : {ℓ : Level} (X : FinSet ℓ) (f : fst X → ℚ)
  → ((x : fst X) → NonNegative (f x)) → NonNegative (qsum X f)
qsum-nonnegative {ℓ} = Ind.elimProp𝟙+ P Pprop base step
  where
  P : FinSet ℓ → Type ℓ
  P X = (f : fst X → ℚ) → ((x : fst X) → NonNegative (f x))
    → NonNegative (qsum X f)
  Pprop : (X : FinSet ℓ) → isProp (P X)
  Pprop X = isPropΠ2 (λ _ _ → PT.isPropPropTrunc)
  base : P (Ind.𝟘 {ℓ = ℓ})
  base f fp = subst NonNegative (sym (qsum-empty Ind.𝟘 Empty.rec* f))
    (natℚ-nonnegative 0)
  step : {X : FinSet ℓ} → P X → P (Ind.𝟙 {ℓ = ℓ} Ind.+ X)
  step {X} ih f fp = subst NonNegative (sym (qsum-coproduct Ind.𝟙 X f))
    (nonnegative-add
      (subst NonNegative (sym (qsum-singleton Ind.𝟙 isContrUnit* (λ u → f (inl u))))
        (fp (inl tt*)))
      (ih (λ x → f (inr x)) (λ x → fp (inr x))))

qsum-positive : {ℓ : Level} (X : FinSet ℓ) (f : fst X → ℚ)
  → ((x : fst X) → Positive (f x)) → PT.∥ fst X ∥₁
  → Positive (qsum X f)
qsum-positive {ℓ} = Ind.elimProp𝟙+ P Pprop base step
  where
  P : FinSet ℓ → Type ℓ
  P X = (f : fst X → ℚ) → ((x : fst X) → Positive (f x))
    → PT.∥ fst X ∥₁ → Positive (qsum X f)
  Pprop : (X : FinSet ℓ) → isProp (P X)
  Pprop X = isPropΠ3 (λ _ _ _ → PT.isPropPropTrunc)
  base : P (Ind.𝟘 {ℓ = ℓ})
  base f fp = PT.rec PT.isPropPropTrunc Empty.rec*
  step : {X : FinSet ℓ} → P X → P (Ind.𝟙 {ℓ = ℓ} Ind.+ X)
  step {X} ih f fp inhabited =
    subst Positive (sym (qsum-coproduct Ind.𝟙 X f))
      (positive-add-nonnegative
        (subst Positive (sym (qsum-singleton Ind.𝟙 isContrUnit* (λ u → f (inl u))))
          (fp (inl tt*)))
        (qsum-nonnegative X (λ x → f (inr x))
          (λ x → positive→nonnegative (fp (inr x)))))

-- Unlike the reviewed same-universe weightedSum-equiv wrapper, this lemma
-- allows the source and target finite sets to inhabit distinct universes.
-- It uses their actual equivalence and the existing witness-independent sum.
open import Cubical.Foundations.Equiv using (_≃_; invEq; invEquiv; retEq; secEq; compEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.SumFin using (Fin)
open import Cubical.Data.Rationals.Base using (isSetℚ)
open import GroupoidCardinality using (ℚAdd; sumFinite)
open import BigSumReindex using (commMonoid-bigSum-reindex)
import FiniteSums as FS

qsum-equiv : {ℓ ℓ' : Level} (X : FinSet ℓ) (Y : FinSet ℓ')
  → (e : fst X ≃ fst Y) (f : fst Y → ℚ)
  → qsum X (f ∘ fst e) ≡ qsum Y f
qsum-equiv X Y e f = PT.rec (isSetℚ _ _) go (snd (snd X))
  where
  reindex = commMonoid-bigSum-reindex ℚAdd
  n = fst (snd X)
  go : (a : fst X ≃ Fin n) → qsum X (f ∘ fst e) ≡ qsum Y f
  go a = qsum-β X (f ∘ fst e)
    ∙ FS.weightedSum-witness-independent ℚAdd reindex (snd X)
      (n , PT.∣ a ∣₁) (f ∘ fst e)
    ∙ FS.weightedSum-β ℚAdd reindex a (f ∘ fst e)
    ∙ sym enum-path
    ∙ sym (FS.weightedSum-β ℚAdd reindex b f)
    ∙ FS.weightedSum-witness-independent ℚAdd reindex (n , PT.∣ b ∣₁) (snd Y) f
    ∙ sym (qsum-β Y f)
    where
    b : fst Y ≃ Fin n
    b = compEquiv (invEquiv e) a
    inv-path : (i : Fin n) → invEq b i ≡ fst e (invEq a i)
    inv-path i = cong (invEq b) (sym p) ∙ retEq b (fst e (invEq a i))
      where
      p : fst b (fst e (invEq a i)) ≡ i
      p = cong (fst a) (retEq e (invEq a i)) ∙ secEq a i
    enum-path : FS.enumSum ℚAdd f b ≡ FS.enumSum ℚAdd (f ∘ fst e) a
    enum-path = cong (FS.bigSum ℚAdd) (funExt (λ i → cong f (inv-path i)))
