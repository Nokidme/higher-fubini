{-# OPTIONS --cubical --safe #-}
module ComponentOrbits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport using
  (substComposite; subst⁻Subst)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ

module _ {ℓ : Level} {B : Type ℓ} (b₀ : B)
  (connected : isContr ST.∥ B ∥₂) (P : B → Type ℓ) where

  FiberComponents : B → Type ℓ
  FiberComponents b = ST.∥ P b ∥₂

  transport-components : {b c : B} → b ≡ c
    → FiberComponents b → FiberComponents c
  transport-components = subst FiberComponents

  OrbitRel : FiberComponents b₀ → FiberComponents b₀ → Type ℓ
  OrbitRel s t = PT.∥ Σ[ p ∈ b₀ ≡ b₀ ] transport-components p s ≡ t ∥₁

  Orbit : Type ℓ
  Orbit = FiberComponents b₀ SQ./ OrbitRel

  total-components : Type ℓ
  total-components = ST.∥ Σ B P ∥₂

  base→total : FiberComponents b₀ → total-components
  base→total = ST.rec ST.isSetSetTrunc λ x → ST.∣ b₀ , x ∣₂

  transport-components-pt : {b c : B} (p : b ≡ c) (x : P b)
    → transport-components p ST.∣ x ∣₂ ≡ ST.∣ subst P p x ∣₂
  transport-components-pt {b = b} =
    J (λ c p → (x : P b)
      → transport-components p ST.∣ x ∣₂ ≡ ST.∣ subst P p x ∣₂)
      (λ x → refl)

  base-total-path : (b : B) (x : P b) (p : b ≡ b₀)
    → base→total (transport-components p ST.∣ x ∣₂)
      ≡ ST.∣ b , x ∣₂
  base-total-path b x p =
    cong base→total (transport-components-pt p x)
    ∙ sym (cong ST.∣_∣₂ (ΣPathP (p , subst-filler P p x)))

  loop-total-path : (p : b₀ ≡ b₀) (s : FiberComponents b₀)
    → base→total (transport-components p s) ≡ base→total s
  loop-total-path p = ST.elim
    (λ _ → isProp→isSet (ST.isSetSetTrunc _ _))
    (λ x → base-total-path b₀ x p)

  orbit→total : Orbit → total-components
  orbit→total = SQ.rec ST.isSetSetTrunc base→total respects-orbit
    where
    respects-orbit : (s t : FiberComponents b₀) → OrbitRel s t
      → base→total s ≡ base→total t
    respects-orbit s t = PT.rec
      (ST.isSetSetTrunc _ _)
      (λ { (p , h) → sym (loop-total-path p s) ∙ cong base→total h })

  to-base : (b : B) → PT.∥ b ≡ b₀ ∥₁
  to-base b = ST.PathIdTrunc₀Iso .Iso.fun
    (sym (connected .snd ST.∣ b ∣₂) ∙ connected .snd ST.∣ b₀ ∣₂)

  change-choice : (b : B) (x : P b) (p q : b ≡ b₀)
    → transport-components (sym p ∙ q)
        (transport-components p ST.∣ x ∣₂)
      ≡ transport-components q ST.∣ x ∣₂
  change-choice b x p q =
    substComposite FiberComponents (sym p) q
      (transport-components p ST.∣ x ∣₂)
    ∙ cong (transport-components q)
        (subst⁻Subst FiberComponents p ST.∣ x ∣₂)

  choice-orbit-step : (b : B) (x : P b) (p q : b ≡ b₀)
    → OrbitRel (transport-components p ST.∣ x ∣₂)
        (transport-components q ST.∣ x ∣₂)
  choice-orbit-step b x p q =
    PT.∣ ((sym p ∙ q) , change-choice b x p q) ∣₁

  component-at-base-by : (b : B) → P b → PT.∥ b ≡ b₀ ∥₁ → Orbit
  component-at-base-by b x = PT.rec→Set SQ.squash/
    (λ p → SQ.[ transport-components p ST.∣ x ∣₂ ])
    (λ p q → SQ.eq/ _ _ (choice-orbit-step b x p q))

  component-at-base : (b : B) → P b → Orbit
  component-at-base b x = component-at-base-by b x (to-base b)

  total→orbit : total-components → Orbit
  total→orbit = ST.rec SQ.squash/ λ { (b , x) → component-at-base b x }

  total→orbit→total : (z : total-components)
    → orbit→total (total→orbit z) ≡ z
  total→orbit→total = ST.elim
    (λ _ → isProp→isSet (ST.isSetSetTrunc _ _))
    total-point
    where
    total-point : (z : Σ B P)
      → orbit→total (total→orbit ST.∣ z ∣₂) ≡ ST.∣ z ∣₂
    total-point (b , x) = PT.elim
      {P = λ t → orbit→total (component-at-base-by b x t) ≡ ST.∣ b , x ∣₂}
      (λ _ → ST.isSetSetTrunc _ _)
      (λ p → base-total-path b x p)
      (to-base b)

  base-orbit-raw : (x : P b₀) (p : b₀ ≡ b₀)
    → SQ.[ transport-components p ST.∣ x ∣₂ ] ≡ SQ.[ ST.∣ x ∣₂ ]
  base-orbit-raw x p = SQ.eq/ {R = OrbitRel} _ _ orbit-witness
    where
    orbit-witness : OrbitRel (transport-components p ST.∣ x ∣₂) ST.∣ x ∣₂
    orbit-witness =
      PT.∣ (sym p , subst⁻Subst FiberComponents p ST.∣ x ∣₂) ∣₁

  base-orbit-path : (x : P b₀)
    → component-at-base b₀ x ≡ SQ.[ ST.∣ x ∣₂ ]
  base-orbit-path x = PT.elim
    {P = λ t → component-at-base-by b₀ x t ≡ SQ.[ ST.∣ x ∣₂ ]}
    (λ _ → SQ.squash/ _ _)
    (base-orbit-raw x)
    (to-base b₀)

  orbit→total→orbit : (o : Orbit)
    → total→orbit (orbit→total o) ≡ o
  orbit→total→orbit = SQ.elimProp
    (λ _ → SQ.squash/ _ _)
    (ST.elim
      (λ _ → isProp→isSet (SQ.squash/ _ _))
      base-orbit-path)

  component-orbit-iso : Iso total-components Orbit
  component-orbit-iso = iso total→orbit orbit→total
    orbit→total→orbit total→orbit→total

  component-orbit-equiv : total-components ≃ Orbit
  component-orbit-equiv = isoToEquiv component-orbit-iso
