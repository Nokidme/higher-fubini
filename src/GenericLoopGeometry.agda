{-# OPTIONS --cubical --safe #-}
module GenericLoopGeometry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path using (symIso)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; ΣPathTransport≃PathΣ)
open import Cubical.Data.Nat using (ℕ; suc)
open import GenericFinite
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import GenericMonodromy using (componentAction)
open import ActionGroupoid using (act)

module _ {ℓ : Level} {B : Type ℓ} (P : B → Type ℓ) where
  component-transport-point : {b c : B} (p : b ≡ c) (x : P b)
    → subst (λ y → ST.∥ P y ∥₂) p ST.∣ x ∣₂ ≡ ST.∣ subst P p x ∣₂
  component-transport-point {b = b} p =
    J (λ c p → (x : P b)
      → subst (λ y → ST.∥ P y ∥₂) p ST.∣ x ∣₂ ≡ ST.∣ subst P p x ∣₂)
      (λ x → refl) p

  module _ (b : B) (x : P b) where
    inverseLift : (b ≡ b) → Type ℓ
    inverseLift p = subst P (sym p) x ≡ x

    inverseLiftTotal : Type ℓ
    inverseLiftTotal = Σ (b ≡ b) inverseLift

    inverseLiftTotal-equiv : inverseLiftTotal ≃ Path (Σ B P) (b , x) (b , x)
    inverseLiftTotal-equiv = compEquiv
      (Σ-cong-equiv-fst {B = λ p → subst P p x ≡ x} (isoToEquiv symIso))
      (ΣPathTransport≃PathΣ (b , x) (b , x))

    inverseLift-mere-fixed : (p : b ≡ b)
      → PT.∥ inverseLift p ∥₁ ≃
        (act (componentAction P b) ST.∣ p ∣₂ ST.∣ x ∣₂ ≡ ST.∣ x ∣₂)
    inverseLift-mere-fixed p = propBiimpl→Equiv PT.isPropPropTrunc (ST.squash₂ _ _)
      (λ h → component-transport-point (sym p) x
        ∙ PT.rec (ST.squash₂ _ _) (cong ST.∣_∣₂) h)
      (λ h → Iso.fun ST.PathIdTrunc₀Iso
        (sym (component-transport-point (sym p) x) ∙ h))

    inverseLift-finite : {n : ℕ} → PF (suc n) (P b)
      → (p : b ≡ b) → PF n (inverseLift p)
    inverseLift-finite {n = n} finite p = PF-hom {n = n} finite (subst P (sym p) x) x
