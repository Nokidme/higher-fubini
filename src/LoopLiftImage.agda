{-# OPTIONS --cubical --safe #-}
module LoopLiftImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST

-- This geometric image theorem requires no finiteness, connectedness,
-- chosen path, or groupoid hypothesis on the family.
module _ {ℓ ℓ' : Level} {B : Type ℓ} (P : B → Type ℓ') where

  component-transport-point : {b c : B} (p : b ≡ c) (x : P b)
    → subst (λ y → ST.∥ P y ∥₂) p ST.∣ x ∣₂
      ≡ ST.∣ subst P p x ∣₂
  component-transport-point {b = b} p x =
    J (λ c p → subst (λ y → ST.∥ P y ∥₂) p ST.∣ x ∣₂
      ≡ ST.∣ subst P p x ∣₂)
      (substRefl {B = λ y → ST.∥ P y ∥₂} ST.∣ x ∣₂
        ∙ cong ST.∣_∣₂ (sym (substRefl {B = P} x))) p

  module _ (b : B) (x : P b) where
    private
      e : Σ B P
      e = b , x

    LoopLift : (b ≡ b) → Type ℓ'
    LoopLift p = subst P p x ≡ x

    TotalLoopImage : (b ≡ b) → Type (ℓ-max ℓ ℓ')
    TotalLoopImage p = PT.∥ Σ[ q ∈ (e ≡ e) ] cong fst q ≡ p ∥₁

    FixedComponent : (b ≡ b) → Type ℓ'
    FixedComponent p = subst (λ y → ST.∥ P y ∥₂) p ST.∣ x ∣₂ ≡ ST.∣ x ∣₂

    lift→total-loop : {p : b ≡ b} → LoopLift p
      → Σ[ q ∈ (e ≡ e) ] cong fst q ≡ p
    lift→total-loop {p} h = (λ i → p i , toPathP {A = λ j → P (p j)} h i) , refl

    total-loop→lift : {p : b ≡ b}
      → (Σ[ q ∈ (e ≡ e) ] cong fst q ≡ p) → LoopLift p
    total-loop→lift (q , r) = subst LoopLift r (fromPathP (λ i → snd (q i)))

    total-loop-image≃mere-lift : (p : b ≡ b)
      → TotalLoopImage p ≃ PT.∥ LoopLift p ∥₁
    total-loop-image≃mere-lift p = propBiimpl→Equiv PT.isPropPropTrunc PT.isPropPropTrunc
      (PT.map total-loop→lift) (PT.map lift→total-loop)

    mere-lift≃fixed-component : (p : b ≡ b)
      → PT.∥ LoopLift p ∥₁ ≃ FixedComponent p
    mere-lift≃fixed-component p =
      propBiimpl→Equiv PT.isPropPropTrunc (ST.isSetSetTrunc _ _)
        (λ h → component-transport-point p x
          ∙ PT.rec (ST.isSetSetTrunc _ _) (cong ST.∣_∣₂) h)
        (λ h → Iso.fun ST.PathIdTrunc₀Iso
          (sym (component-transport-point p x) ∙ h))

    -- Exactness at untruncated base loops: a loop is in the mere image of
    -- total-loop projection iff its monodromy fixes the actual fiber component.
    total-loop-image≃fixed-component : (p : b ≡ b)
      → TotalLoopImage p ≃ FixedComponent p
    total-loop-image≃fixed-component p =
      compEquiv (total-loop-image≃mere-lift p) (mere-lift≃fixed-component p)
