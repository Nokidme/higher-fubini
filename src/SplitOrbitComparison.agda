{-# OPTIONS --cubical --safe #-}
module SplitOrbitComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Rationals.Base using (ℚ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import SplitGeneratorDescent using (descend-generator-equality)
open import SplitEquivalenceBeta using (compare-along-inverse)

abstract
  compare-components-from-generators : {ℓ : Level} {X C : Type ℓ}
    {R : ST.∥ X ∥₂ → ST.∥ X ∥₂ → Type ℓ}
    (e : C ≃ (ST.∥ X ∥₂ SQ./ R))
    (embed : X → C)
    (f : C → ℚ) (g : ST.∥ X ∥₂ SQ./ R → ℚ)
    → ((x : X) → equivFun e (embed x) ≡ SQ.[ ST.∣ x ∣₂ ])
    → ((x : X) → f (embed x) ≡ g SQ.[ ST.∣ x ∣₂ ])
    → (o : ST.∥ X ∥₂ SQ./ R) → f (invEq e o) ≡ g o
  compare-components-from-generators e embed f g beta local =
    descend-generator-equality (λ o → f (invEq e o)) g
      (λ x → compare-along-inverse e f (embed x) SQ.[ ST.∣ x ∣₂ ] (beta x) ∙ local x)
