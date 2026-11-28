{-# OPTIONS --cubical --safe #-}
module TotalComponentChecks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.FinSet.Properties using (isFinSetBool)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv; isContr→card≡1)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import HigherC2
open import MonodromyChecks using (bool-groupoid; higher-monodromy-orbits≃Bool)
open import FiniteTotalComponents
open import PathFamily using (path-fiber-finite)

private
  P : K₂ → Type₀
  P _ = Bool
  pf : (b : K₂) → PiFiniteGroupoid (P b)
  pf _ = bool-groupoid

higher-total-components≃Bool : ST.∥ Σ K₂ P ∥₂ ≃ Bool
higher-total-components≃Bool = compEquiv
  (total-components-equiv-monodromy-orbits K₂-finite base
    K₂-components-contractible P pf)
  higher-monodromy-orbits≃Bool

higher-total-component-count :
  fst (total-components-finite K₂-finite base K₂-components-contractible P pf) ≡ 2
higher-total-component-count = cardEquiv
  (_ , total-components-finite K₂-finite base K₂-components-contractible P pf)
  (Bool , isFinSetBool) PT.∣ higher-total-components≃Bool ∣₁

private
  Q : K₂ → Type₀
  Q y = base ≡ y
  qf : (b : K₂) → PiFiniteGroupoid (Q b)
  qf = path-fiber-finite K₂-finite K₂-components-contractible base
  total-path-components-contractible : isContr ST.∥ Σ K₂ Q ∥₂
  total-path-components-contractible = ST.∣ base , refl ∣₂ ,
    ST.elim (λ _ → isProp→isSet (ST.isSetSetTrunc _ _))
      (λ y → cong ST.∣_∣₂ (snd (isContrSingl base) y))

higher-path-total-component-count :
  fst (total-components-finite K₂-finite base K₂-components-contractible Q qf) ≡ 1
higher-path-total-component-count = isContr→card≡1
  (_ , total-components-finite K₂-finite base K₂-components-contractible Q qf)
  total-path-components-contractible
