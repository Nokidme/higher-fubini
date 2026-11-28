{-# OPTIONS --cubical --safe #-}
module SplitGeneratorDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ

-- Equality-valued elimination only: no representative is chosen.
abstract
  descend-generator-equality : {ℓ : Level} {X : Type ℓ}
    {R : ST.∥ X ∥₂ → ST.∥ X ∥₂ → Type ℓ}
    (f g : ST.∥ X ∥₂ SQ./ R → ℚ)
    → ((x : X) → f SQ.[ ST.∣ x ∣₂ ] ≡ g SQ.[ ST.∣ x ∣₂ ])
    → (o : ST.∥ X ∥₂ SQ./ R) → f o ≡ g o
  descend-generator-equality f g pointwise =
    SQ.elimProp (λ _ → isSetℚ _ _)
      (ST.elim (λ _ → isProp→isSet (isSetℚ _ _)) pointwise)
