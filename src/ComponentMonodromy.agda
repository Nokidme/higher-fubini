{-# OPTIONS --cubical --safe #-}
module ComponentMonodromy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Rationals.Base using (isSetℚ)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid; component-weight)

module _ {ℓ : Level} {B : Type ℓ} (P : B → Type ℓ)
  (fiber-finite : (b : B) → PiFiniteGroupoid (P b)) where

  FiberComponents : B → Type ℓ
  FiberComponents b = ST.∥ P b ∥₂

  -- Transport preserves the intrinsic weight, not just the cardinality of F.
  transport-preserves-weight : {b c : B} (p : b ≡ c)
    (s : FiberComponents b)
    → component-weight (fiber-finite c) (subst FiberComponents p s)
      ≡ component-weight (fiber-finite b) s
  transport-preserves-weight {b = b} p =
    J (λ c p → (s : FiberComponents b)
        → component-weight (fiber-finite c) (subst FiberComponents p s)
          ≡ component-weight (fiber-finite b) s)
      (λ s → cong (component-weight (fiber-finite b))
        (substRefl {B = FiberComponents} s)) p

  module _ (b : B) where
    LoopClasses : Type ℓ
    LoopClasses = ST.∥ b ≡ b ∥₂

    class-product : LoopClasses → LoopClasses → LoopClasses
    class-product = ST.rec2 ST.isSetSetTrunc (λ p q → ST.∣ p ∙ q ∣₂)

    monodromy : LoopClasses → FiberComponents b → FiberComponents b
    monodromy = ST.rec (isSetΠ (λ _ → ST.isSetSetTrunc))
      (λ p s → subst FiberComponents p s)

    monodromy-identity : (s : FiberComponents b)
      → monodromy ST.∣ refl ∣₂ s ≡ s
    monodromy-identity = substRefl {B = FiberComponents}

    -- Concatenation convention gives a right action: first p, then q.
    monodromy-composition : (p q : LoopClasses) (s : FiberComponents b)
      → monodromy (class-product p q) s ≡ monodromy q (monodromy p s)
    monodromy-composition = ST.elim2
      (λ p q → isSetΠ (λ s → isProp→isSet (ST.isSetSetTrunc _ _)))
      (λ p q s → substComposite FiberComponents p q s)

    monodromy-preserves-weight : (p : LoopClasses) (s : FiberComponents b)
      → component-weight (fiber-finite b) (monodromy p s)
        ≡ component-weight (fiber-finite b) s
    monodromy-preserves-weight = ST.elim
      (λ p → isSetΠ (λ s → isProp→isSet (isSetℚ _ _)))
      (λ p s → transport-preserves-weight p s)
