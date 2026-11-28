{-# OPTIONS --cubical --safe #-}
module FundamentalImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
import ComponentMonodromy as CM
open import LoopLiftImage

module _ {ℓ : Level} {B : Type ℓ} (P : B → Type ℓ)
  (fiber-finite : (b : B) → PiFiniteGroupoid (P b)) (b : B) (x : P b) where

  private
    e : Σ B P
    e = b , x

  projected-loop-class : ST.∥ e ≡ e ∥₂ → ST.∥ b ≡ b ∥₂
  projected-loop-class = ST.map (cong fst)

  ClassImage : ST.∥ b ≡ b ∥₂ → Type ℓ
  ClassImage g = PT.∥ fiber projected-loop-class g ∥₁

  ClassFixesComponent : ST.∥ b ≡ b ∥₂ → Type ℓ
  ClassFixesComponent g =
    CM.monodromy P fiber-finite b g ST.∣ x ∣₂ ≡ ST.∣ x ∣₂

  private
    raw→class : {p : b ≡ b} → TotalLoopImage P b x p → ClassImage ST.∣ p ∣₂
    raw→class = PT.map (λ { (q , h) → ST.∣ q ∣₂ , cong ST.∣_∣₂ h })

    class→raw : {p : b ≡ b} → ClassImage ST.∣ p ∣₂ → TotalLoopImage P b x p
    class→raw {p} = PT.rec PT.isPropPropTrunc (λ { (q , h) → representatives q h })
      where
      representatives : (q : ST.∥ e ≡ e ∥₂)
        → projected-loop-class q ≡ ST.∣ p ∣₂ → TotalLoopImage P b x p
      representatives = ST.elim
        (λ _ → isProp→isSet (isPropΠ (λ _ → PT.isPropPropTrunc)))
        (λ q h → PT.rec PT.isPropPropTrunc
          (λ r → PT.∣ q , r ∣₁) (Iso.fun ST.PathIdTrunc₀Iso h))

  -- Exactness through pi0: the image of pi1(total)->pi1(base) is exactly
  -- the classes whose actual component transport fixes the chosen fiber point.
  class-image≃fixed-component : (g : ST.∥ b ≡ b ∥₂)
    → ClassImage g ≃ ClassFixesComponent g
  class-image≃fixed-component = ST.elim
    (λ g → isProp→isSet (isOfHLevel≃ 1 PT.isPropPropTrunc
      (ST.isSetSetTrunc _ _)))
    (λ p → compEquiv
      (propBiimpl→Equiv PT.isPropPropTrunc PT.isPropPropTrunc class→raw raw→class)
      (total-loop-image≃fixed-component P b x p))
