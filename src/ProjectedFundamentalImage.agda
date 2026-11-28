{-# OPTIONS --cubical --safe #-}
module ProjectedFundamentalImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rCancel; symInvo)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma using (Σ-cong-equiv)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
open import MonodromyAction using (component-action; fundamental-group-finite)
open import ActionGroupoid using (act; Transporter)
import FiniteTransporters as FT
open import FundamentalImage

module _ {ℓ : Level} {B : Type ℓ} (P : B → Type ℓ)
  (fiber-finite : (b : B) → PiFiniteGroupoid (P b))
  (base-finite : PiFinite2 B) (b : B) (x : P b) where

  private
    C : B → Type ℓ
    C y = ST.∥ P y ∥₂
    z : C b
    z = ST.∣ x ∣₂
    α = component-action P fiber-finite b
    gf = fundamental-group-finite P fiber-finite b base-finite
    sf = PiFiniteGroupoid.finite-components (fiber-finite b)

    invert-fixed : (p : b ≡ b) → subst C p z ≡ z → subst C (sym p) z ≡ z
    invert-fixed p h = cong (subst C (sym p)) (sym h)
      ∙ sym (substComposite C p (sym p) z)
      ∙ cong (λ q → subst C q z) (rCancel p)
      ∙ substRefl {B = C} z

  LeftStabilizer : Type ℓ
  LeftStabilizer = Transporter α z z

  private
    right→left : (g : ST.∥ b ≡ b ∥₂)
      → ClassFixesComponent P fiber-finite b x g → act α g z ≡ z
    right→left = ST.elim
      (λ _ → isProp→isSet (isPropΠ (λ _ → ST.isSetSetTrunc _ _)))
      (λ p → invert-fixed p)

    left→right : (g : ST.∥ b ≡ b ∥₂)
      → act α g z ≡ z → ClassFixesComponent P fiber-finite b x g
    left→right = ST.elim
      (λ _ → isProp→isSet (isPropΠ (λ _ → ST.isSetSetTrunc _ _)))
      (λ p h → cong (λ q → subst C q z) (sym (symInvo p))
        ∙ invert-fixed (sym p) h)

  ProjectedFundamentalImage : Type ℓ
  ProjectedFundamentalImage = Σ[ g ∈ ST.∥ b ≡ b ∥₂ ] ClassImage P fiber-finite b x g

  projected-image≃left-stabilizer : ProjectedFundamentalImage ≃ LeftStabilizer
  projected-image≃left-stabilizer = Σ-cong-equiv (idEquiv _)
    (λ g → compEquiv (class-image≃fixed-component P fiber-finite b x g)
      (propBiimpl→Equiv (ST.isSetSetTrunc _ _) (ST.isSetSetTrunc _ _)
        (right→left g) (left→right g)))

  projected-fundamental-image-finite : isFinSet ProjectedFundamentalImage
  projected-fundamental-image-finite = EquivPresIsFinSet
    (invEquiv projected-image≃left-stabilizer) (FT.stabilizer-finite α gf sf z)
