{-# OPTIONS --cubical --safe #-}
module RationalCoproduct where
open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSet⊎)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Rationals.Base using (ℚ)
open import Cubical.Data.Rationals.Properties using (_+_)
open import FiniteFubini using (weightedSum-⊎)
open import GroupoidCardinality using (sumFinite; ℚAdd)
open import BigSumReindex using (commMonoid-bigSum-reindex)

abstract
  rational-sum-coproduct : {ℓ : Level} {A B : Type ℓ}
    (p : isFinSet A) (q : isFinSet B) (f : A ⊎ B → ℚ)
    → sumFinite (isFinSet⊎ (A , p) (B , q)) f
      ≡ sumFinite p (λ a → f (inl a)) + sumFinite q (λ b → f (inr b))
  rational-sum-coproduct p q f =
    weightedSum-⊎ ℚAdd (commMonoid-bigSum-reindex ℚAdd) p q f
