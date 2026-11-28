{-# OPTIONS --cubical --safe #-}
module MonodromyChecks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Bool.Properties using (isSetBool)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using
  (EquivPresIsFinSet; isFinSetBool; isContr→isFinSet)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
import Cubical.HITs.PropositionalTruncation as PT
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2; piFiniteGroupoid-isProp)
open import ActionGroupoid using (act; act-id)
import FiniteOrbits as FO
open import HigherC2
open import MonodromyAction

bool-groupoid : PiFiniteGroupoid Bool
PiFiniteGroupoid.groupoid bool-groupoid = isSet→isGroupoid isSetBool
PiFiniteGroupoid.finite-components bool-groupoid = EquivPresIsFinSet
  (invEquiv (ST.setTruncIdempotent≃ isSetBool)) isFinSetBool
PiFiniteGroupoid.finite-loops bool-groupoid x =
  isContr→isFinSet (refl , isSetBool x x refl)

private
  P : K₂ → Type₀
  P _ = Bool
  pf : (b : K₂) → PiFiniteGroupoid (P b)
  pf _ = bool-groupoid
  α = component-action P pf base
  gf = fundamental-group-finite P pf base K₂-finite
  sf = PiFiniteGroupoid.finite-components bool-groupoid

-- The actual π1 of this higher base has one element, while its π2 has two.
higher-fundamental-group-count : fst gf ≡ 1
higher-fundamental-group-count =
  cong (λ g → fst (PiFiniteGroupoid.finite-components g))
    (piFiniteGroupoid-isProp (PiFinite2.finite-loop-groupoids K₂-finite base)
      base-loop-groupoid-finite)
  ∙ base-loop-component-count

higher-monodromy-trivial : (g : LoopClasses base) (s : ST.∥ Bool ∥₂)
  → act α g s ≡ s
higher-monodromy-trivial g s = cong (λ k → act α k s)
  (sym (snd base-loop-components-contractible g)
    ∙ snd base-loop-components-contractible ST.∣ refl ∣₂)
  ∙ act-id α s

private
  O = FO.OrbitSet α gf sf
  forget : O → ST.∥ Bool ∥₂
  forget = SQ.rec ST.isSetSetTrunc (λ s → s)
    (λ x y → PT.rec (ST.isSetSetTrunc x y)
      (λ { (g , p) → sym (higher-monodromy-trivial g x) ∙ p }))
  forward : ST.∥ Bool ∥₂ → O
  forward = SQ.[_]
  right-inverse : (s : ST.∥ Bool ∥₂) → forget (forward s) ≡ s
  right-inverse s = refl
  left-inverse : (o : O) → forward (forget o) ≡ o
  left-inverse = SQ.elimProp (λ _ → SQ.squash/ _ _) (λ s → refl)

higher-monodromy-orbits≃Bool : O ≃ Bool
higher-monodromy-orbits≃Bool = compEquiv
  (isoToEquiv (iso forget forward right-inverse left-inverse))
  (ST.setTruncIdempotent≃ isSetBool)

higher-monodromy-orbit-count : fst (FO.orbits-finite α gf sf) ≡ 2
higher-monodromy-orbit-count = cardEquiv
  (O , FO.orbits-finite α gf sf) (Bool , isFinSetBool)
  (PT.∣ higher-monodromy-orbits≃Bool ∣₁)
