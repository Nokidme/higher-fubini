{-# OPTIONS --cubical --safe #-}
module SplitEquivalenceBeta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv

abstract
  inverse-from-forward : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'}
    (e : X ≃ Y) (x : X) (y : Y)
    → equivFun e x ≡ y → invEq e y ≡ x
  inverse-from-forward e x y p = cong (invEq e) (sym p) ∙ retEq e x

  compare-along-inverse : {ℓ ℓ' ℓ'' : Level} {X : Type ℓ} {Y : Type ℓ'}
    {Z : Type ℓ''} (e : X ≃ Y) (f : X → Z) (x : X) (y : Y)
    → equivFun e x ≡ y → f (invEq e y) ≡ f x
  compare-along-inverse e f x y p = cong f (inverse-from-forward e x y p)
