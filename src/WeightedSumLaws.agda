{-# OPTIONS --cubical --safe #-}
module WeightedSumLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_>_)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
open import Cubical.Data.Rationals.Properties using
  (_+_; _·_; ·DistL+; ·DistR+; ·AnnihilR; ·AnnihilL)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt*; isContrUnit*)
open import Cubical.Data.Empty as Empty using (rec*)
import Cubical.Data.FinSet.Induction as Ind
open import OpaqueRationalSums using
  (qsum; qsum-β; qsum-empty; qsum-singleton; qsum-coproduct)
open import GroupoidCardinality using (ℚAdd)
open import FiniteEvaluation using (finiteSum-const)
import FiniteSums as FS
import RationalCounting as RC

-- Scalar multiplication is proved to commute with the independently defined
-- sum. This is not a linearity assumption in a weighted mass theorem.
qsum-scale : {ℓ : Level} (X : FinSet ℓ) (a : ℚ) (f : fst X → ℚ)
  → qsum X (λ x → a · f x) ≡ a · qsum X f
qsum-scale {ℓ} = Ind.elimProp𝟙+ P Pprop base step
  where
  P : FinSet ℓ → Type ℓ
  P X = (a : ℚ) (f : fst X → ℚ)
    → qsum X (λ x → a · f x) ≡ a · qsum X f
  Pprop : (X : FinSet ℓ) → isProp (P X)
  Pprop X = isPropΠ2 (λ _ _ → isSetℚ _ _)
  base : P (Ind.𝟘 {ℓ = ℓ})
  base a f = qsum-empty (Ind.𝟘 {ℓ = ℓ}) Empty.rec* (λ x → a · f x)
    ∙ sym (·AnnihilR a)
    ∙ cong (a ·_) (sym (qsum-empty (Ind.𝟘 {ℓ = ℓ}) Empty.rec* f))
  step : {X : FinSet ℓ} → P X → P (Ind.𝟙 {ℓ = ℓ} Ind.+ X)
  step {X} ih a f = qsum-coproduct (Ind.𝟙 {ℓ = ℓ}) X (λ x → a · f x)
    ∙ cong₂ _+_
      (qsum-singleton (Ind.𝟙 {ℓ = ℓ}) isContrUnit* (λ u → a · f (inl u))
        ∙ cong (a ·_) (sym (qsum-singleton (Ind.𝟙 {ℓ = ℓ}) isContrUnit*
          (λ u → f (inl u)))))
      (ih a (λ x → f (inr x)))
    ∙ sym (·DistL+ a
      (qsum (Ind.𝟙 {ℓ = ℓ}) (λ u → f (inl u)))
      (qsum X (λ x → f (inr x))))
    ∙ cong (a ·_) (sym (qsum-coproduct (Ind.𝟙 {ℓ = ℓ}) X f))

qsum-constant : {ℓ : Level} (X : FinSet ℓ) (a : ℚ)
  → qsum X (λ _ → a) ≡ FS.repeat ℚAdd (fst (snd X)) a
qsum-constant X a = qsum-β X (λ _ → a) ∙ finiteSum-const ℚAdd (snd X) a

-- Adapted from the checked diagnostic RationalScaleProbe by the weighted
-- proof unit; now promoted to an accepted root with no probe dependency.
ratio-scale : (n d : ℕ) (dp : d > 0) (a : ℚ)
  → RC.r n d dp · a ≡ RC.r 1 d dp · FS.repeat ℚAdd n a
ratio-scale zero d dp a = cong (_· a) (RC.r-zero d dp)
  ∙ ·AnnihilL a ∙ sym (·AnnihilR (RC.r 1 d dp))
ratio-scale (suc n) d dp a =
  cong (_· a) (sym (RC.r-add 1 n d dp))
  ∙ ·DistR+ (RC.r 1 d dp) (RC.r n d dp) a
  ∙ cong (λ z → RC.r 1 d dp · a + z) (ratio-scale n d dp a)
  ∙ sym (·DistL+ (RC.r 1 d dp) a (FS.repeat ℚAdd n a))
