{-# OPTIONS --cubical --safe #-}
module BaseFiberComponents where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁)
import Cubical.HITs.SetTruncation as ST

-- This result needs no finite/h-level assumption on the fibers: it is a
-- geometric input to the later finite component-orbit counting argument.
module _ {ℓ : Level} {B : Type ℓ} (b₀ : B)
  (connected : isContr ST.∥ B ∥₂) (P : B → Type ℓ) where

  BaseComponents : Type ℓ
  BaseComponents = ST.∥ P b₀ ∥₂

  TotalComponents : Type ℓ
  TotalComponents = ST.∥ Σ B P ∥₂

  component-inclusion : BaseComponents → TotalComponents
  component-inclusion = ST.rec ST.isSetSetTrunc (λ x → ST.∣ b₀ , x ∣₂)

  private
    merely-base-path : (b : B) → ∥ b₀ ≡ b ∥₁
    merely-base-path b = Iso.fun ST.PathIdTrunc₀Iso
      (sym (snd connected ST.∣ b₀ ∣₂) ∙ snd connected ST.∣ b ∣₂)

    along-base-path : {b : B} (p : b₀ ≡ b) (x : P b)
      → ∥ Σ[ s ∈ BaseComponents ] component-inclusion s ≡ ST.∣ b , x ∣₂ ∥₁
    along-base-path p = J
      (λ b p → (x : P b)
        → ∥ Σ[ s ∈ BaseComponents ] component-inclusion s ≡ ST.∣ b , x ∣₂ ∥₁)
      (λ x → ∣ ST.∣ x ∣₂ , refl ∣₁) p

  base-fiber-reaches-components : (e : TotalComponents)
    → ∥ Σ[ s ∈ BaseComponents ] component-inclusion s ≡ e ∥₁
  base-fiber-reaches-components = ST.elim
    (λ e → isProp→isSet PT.isPropPropTrunc)
    (λ { (b , x) → PT.rec PT.isPropPropTrunc
      (λ p → along-base-path p x) (merely-base-path b) })
