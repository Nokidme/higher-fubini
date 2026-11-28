{-# OPTIONS --cubical --safe #-}
module LocalExactSequence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import LoopExactness as LE
import ConnectingMap as CM

-- All maps below are installed using a checked equivalence for the ACTUAL
-- family; the comparison is not an extra hypothesis of these theorems.
module _ {ℓ : Level} {B : Type ℓ} (P : B → Type ℓ) (b : B) (x : P b) where
  private
    e : Σ B P
    e = b , x
    comparison = LE.loop-fiber≃fiber-loop P b x

  vertical-loop-inclusion : (x ≡ x) → (e ≡ e)
  vertical-loop-inclusion = LE.fiber-loop-inclusion P b x

  local-connecting-map : (refl {x = b} ≡ refl) → (x ≡ x)
  local-connecting-map = CM.connecting-boundary P b x comparison

  local-connecting-fiber : fiber vertical-loop-inclusion refl ≃ (refl {x = b} ≡ refl)
  local-connecting-fiber = CM.fiber-fiber-loop-inclusion≃double-loop P b x comparison

  connecting-image : ST.∥ x ≡ x ∥₂ → Type ℓ
  connecting-image u = PT.∥ Σ[ β ∈ (refl {x = b} ≡ refl) ]
    ST.∣ local-connecting-map β ∣₂ ≡ u ∥₁

  vertical-kernel : ST.∥ x ≡ x ∥₂ → Type ℓ
  vertical-kernel u = ST.map vertical-loop-inclusion u ≡ ST.∣ refl ∣₂

  exact-at-fiber-loops : (u : ST.∥ x ≡ x ∥₂)
    → connecting-image u ≃ vertical-kernel u
  exact-at-fiber-loops = CM.boundary-image≃inclusion-kernel P b x comparison

  exact-at-total-loops : (u : ST.∥ e ≡ e ∥₂)
    → LE.loop-kernel P b x u ≃ LE.fiber-loop-image P b x u
  exact-at-total-loops = LE.loop-exactness P b x

-- The direct transport-boundary in ConnectingMap is retained separately.
-- Comparison with that formula and the homomorphism/pointing coherences are
-- not silently assumed by these geometric image/kernel equivalences.
