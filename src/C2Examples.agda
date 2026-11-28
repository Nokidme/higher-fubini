{-# OPTIONS --cubical --safe #-}
module C2Examples where

-- The torsor-loop test preserves automorphisms, not a mere set quotient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.HLevels
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet; isFinSetBool)
open import Cubical.Data.Bool
open import Cubical.Data.Bool.Properties
open import Cubical.Data.Sigma.Properties
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.PropositionalTruncation.Properties

TwoTorsors : Type₁
TwoTorsors = Σ (Type₀) (λ A → ∥ Bool ≃ A ∥₁)
base₂ : TwoTorsors
base₂ = Bool , ∣ idEquiv Bool ∣₁

-- Existing BoolReflection classification is reused explicitly.
AutBool≃Bool : (Bool ≃ Bool) ≃ Bool
AutBool≃Bool = compEquiv (invEquiv univalence) (invEquiv BoolReflection.reflectEquiv)

ΩTwoTorsors≃Bool : (base₂ ≡ base₂) ≃ Bool
ΩTwoTorsors≃Bool = compEquiv
  (invEquiv (Σ≡PropEquiv (λ A → isPropPropTrunc)))
  (compEquiv univalence AutBool≃Bool)

negationLoop : base₂ ≡ base₂
negationLoop = Σ≡Prop (λ A → isPropPropTrunc) (ua notEquiv)

-- No quotient contractibility or hcard formula has been proved here.

-- The loop count is obtained from the proven loop equivalence.
loop-is-finite : isFinSet (base₂ ≡ base₂)
loop-is-finite = EquivPresIsFinSet (invEquiv ΩTwoTorsors≃Bool) isFinSetBool

two-loop-count : fst loop-is-finite ≡ 2
two-loop-count = refl

-- This is a direct guard against erasing the stabilizer by set truncation.
torsors-not-set : isSet TwoTorsors → ⊥
torsors-not-set h = false≢true
  (isOfHLevelRespectEquiv 1 ΩTwoTorsors≃Bool (h base₂ base₂) false true)

-- Every torsor is merely connected to the base; no representative is chosen.
connected-torsors : (T : TwoTorsors) → ∥ base₂ ≡ T ∥₁
connected-torsors T = PT.rec isPropPropTrunc
  (λ e → ∣ Σ≡Prop (λ A → isPropPropTrunc) (ua e) ∣₁) (snd T)
